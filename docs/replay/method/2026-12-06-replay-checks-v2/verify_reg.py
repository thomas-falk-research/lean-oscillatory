#!/usr/bin/env python3
"""Step 0 of an acceptance replay that registers the version-2 checks (2026-12-06): the registration itself.

Usage: verify_reg.py REGDIR ROOTS REFLOG_NAME
  REGDIR       the registration directory, from which every check of the replay is then run
  ROOTS        the repository's pinned roots (stamps/roots at the subject commit)
  REFLOG_NAME  the file name, inside REGDIR, of the accepted reference log that strict.py and binding.py read

Checks, each printed OK or BAD:
  V1  PREREG-HASHES.txt and REGDIR agree exactly: REGDIR holds only regular files (no directory, symbolic link or other
      entry); every file other than PREREG-HASHES.txt and the three tokens freetsa.tsr, digicert.tsr and sectigo.tsr is
      listed; every line of the list is "<64 hex>  <name>" with a plain name, no name twice; every listed file exists;
      and each SHA-256 matches (no file missing, extra or changed);
  V2  the registration holds every file the method needs, the reference log included: run.py, verify_reg.py, check.py,
      supplement.py, binding.py, strict.py, plants.py, expect.py, tsa.sh, METHOD.md, expected.json, config.json and
      REFLOG_NAME;
  V3  the copy of verify_reg.py that is running is REGDIR's own, so the verified copy is the one that runs;
  V4  three RFC 3161 tokens (freetsa, digicert, sectigo) verify over PREREG-HASHES.txt against their pinned roots
      (openssl ts -verify: signature, certificate chain and message imprint).
Exits 0 only if all are OK. It establishes that the scripts and the reference log a replay runs with are the ones
time-stamped before its launch; it says nothing about the run itself. Stdlib only, plus openssl."""
import hashlib, os, re, stat, subprocess, sys

REGDIR, ROOTS, REFLOG_NAME = os.path.abspath(sys.argv[1]), os.path.abspath(sys.argv[2]), sys.argv[3]
res = []


def ob(name, ok, detail=""):
    res.append(bool(ok)); print(("OK   " if ok else "BAD  ") + name + (("  " + detail) if detail else ""))


def sha(p):
    return hashlib.sha256(open(p, "rb").read()).hexdigest()


TOKENS = ("freetsa.tsr", "digicert.tsr", "sectigo.tsr")
listed, malformed, dup = {}, [], []
for line in open(os.path.join(REGDIR, "PREREG-HASHES.txt")).read().split("\n")[:-1]:
    m = re.match(r"^([0-9a-f]{64})  ([A-Za-z0-9._-]+)$", line)
    if not m or m.group(2) in ("PREREG-HASHES.txt",) + TOKENS:
        malformed.append(line[:80])
    elif m.group(2) in listed:
        dup.append(m.group(2))
    else:
        listed[m.group(2)] = m.group(1)
entries = sorted(os.listdir(REGDIR))
irregular = [f for f in entries if not stat.S_ISREG(os.lstat(os.path.join(REGDIR, f)).st_mode)]
present = [f for f in entries if f not in irregular and f != "PREREG-HASHES.txt" and f not in TOKENS]
changed = sorted(f for f in present if f in listed and sha(os.path.join(REGDIR, f)) != listed[f])
missing, extra = sorted(set(listed) - set(present)), sorted(set(present) - set(listed))
ob("V1 PREREG-HASHES.txt and the registration directory agree exactly",
   not (changed or missing or extra or irregular or malformed or dup),
   f"{len(present)} files; changed {changed}; listed but missing {missing}; present but unlisted {extra}; "
   f"not a regular file {irregular}; malformed lines {malformed}; listed twice {dup}")
need = ["run.py", "verify_reg.py", "check.py", "supplement.py", "binding.py", "strict.py", "plants.py", "expect.py",
        "tsa.sh", "METHOD.md", "expected.json", "config.json", REFLOG_NAME]
ob("V2 the registration holds every file of the method and the reference log", all(n in listed for n in need),
   f"not listed: {[n for n in need if n not in listed]}")
ob("V3 the running verify_reg.py is the registration's own copy",
   os.path.realpath(__file__) == os.path.realpath(os.path.join(REGDIR, "verify_reg.py")), os.path.realpath(__file__))
bad = []
for name, pem in [("freetsa", "freetsa.pem"), ("digicert", "digicert-trusted-root-g4.pem"), ("sectigo", "usertrust-rsa.pem")]:
    tok = os.path.join(REGDIR, name + ".tsr")
    r = subprocess.run(["openssl", "ts", "-verify", "-in", tok, "-data", os.path.join(REGDIR, "PREREG-HASHES.txt"),
                        "-CAfile", os.path.join(ROOTS, pem)], capture_output=True, text=True)
    if r.returncode != 0 or "Verification: OK" not in r.stdout + r.stderr:
        bad.append(name)
ob("V4 three RFC 3161 tokens verify over PREREG-HASHES.txt against the pinned roots", not bad, f"failed: {bad}")
print(f"{'REGISTRATION ALL OK' if all(res) else 'REGISTRATION NOT ALL OK'}: {sum(res)} of {len(res)}")
sys.exit(0 if all(res) else 1)
