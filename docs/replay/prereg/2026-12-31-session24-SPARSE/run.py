#!/usr/bin/env python3
"""Acceptance replay runner, version 2 (2026-12-06). Version 1 was the session-23 registration's runner, adapted from
the session-22 runner (SHA-256 d4cea734…57bc3); version 2 adds tree_after and worktree_after to meta-after.json.

Usage: run.py REPO OUT EXPECT_HEAD LEAN_BIN REGDIR
Runs `make verify-all` in REPO as a new session, with LEAN_BIN (the directory of the registered lean and lake) first on
PATH, and writes to OUT:
  meta-before.json  identities (commit, tree, status, toolchain, machine) taken before the launch
  raw.log           every byte make writes on stdout and stderr, unchanged
  ts.log            the same lines, each prefixed by the wall-clock time it was read (epoch seconds, 3 decimals)
  samples.tsv       every SAMPLE seconds: load, memory, disk, the descendants of make (count, RSS, CPU), the largest
  watch.log         tools/replay_preflight.py watch on make's pid (isolation and disk guard)
  meta-after.json   exit status, rusage of make and its waited descendants, end time, HEAD, tree and status after,
                    and the working-tree content after (every entry of HEAD's tree hashed on disk: worktree_after)
Stdlib only. Refuses to start on a dirty tree, a HEAD other than the one given, a registration directory whose files
do not match its PREREG-HASHES.txt, or any of the variables that change what verify-all runs (CONFIG_VARS) set in its
environment. Changes from the session-22 runner: LEAN_BIN replaces ~/.elan/bin (absent on this machine); meta-before
also records the registration's file hashes, the configuration variables, the resolved lean and lake binaries and
their SHA-256, and the SHA-256 of the Makefile and of tools/replay_preflight.py as read from the working tree.
"""
import hashlib, json, os, platform, shutil, subprocess, sys, threading, time

REPO, OUT, EXPECT_HEAD = os.path.abspath(sys.argv[1]), os.path.abspath(sys.argv[2]), sys.argv[3]
LEAN_BIN, REGDIR = os.path.abspath(sys.argv[4]), os.path.abspath(sys.argv[5])
# Variables that make, the Makefile or the tools read and that would change what verify-all runs (Makefile: LAKE, ONLY,
# JOBS, and make's own MAKEFLAGS, MFLAGS, MAKELEVEL, MAKEFILES, GNUMAKEFLAGS; tools/src: OSCINT_REPLAY_JOBS). The
# registered configuration is every one of them unset.
CONFIG_VARS = ["LAKE", "ONLY", "JOBS", "OSCINT_REPLAY_JOBS", "MAKEFLAGS", "MFLAGS", "MAKELEVEL", "MAKEFILES", "GNUMAKEFLAGS"]
ENV_PATH = LEAN_BIN + ":" + os.environ.get("PATH", "")
SAMPLE = 30.0
CLK = os.sysconf("SC_CLK_TCK")
PAGE = os.sysconf("SC_PAGE_SIZE")


def sh(*cmd):
    r = subprocess.run(cmd, cwd=REPO, capture_output=True, text=True)
    return (r.stdout + r.stderr).strip()


def utc(t=None):
    return time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime(t))


def sha(path):
    try:
        return hashlib.sha256(open(path, "rb").read()).hexdigest()
    except OSError:
        return "absent"


def registration():
    """SHA-256 of every file of REGDIR except PREREG-HASHES.txt and the tokens, and whether they equal its list."""
    files = sorted(f for f in os.listdir(REGDIR) if os.path.isfile(os.path.join(REGDIR, f)) and f != "PREREG-HASHES.txt"
                   and not f.endswith(".tsr"))
    got = {f: sha(os.path.join(REGDIR, f)) for f in files}
    want = {}
    for l in open(os.path.join(REGDIR, "PREREG-HASHES.txt")).read().splitlines():
        h, n = l.split("  ", 1)
        want[n] = h
    return {"dir": REGDIR, "prereg_hashes_sha256": sha(os.path.join(REGDIR, "PREREG-HASHES.txt")), "files": got,
            "matches_prereg_hashes": got == want}


def identities():
    env_path = ENV_PATH
    def tool(*cmd):
        try:
            r = subprocess.run(cmd, cwd=REPO, capture_output=True, text=True, env={**os.environ, "PATH": env_path})
            return (r.stdout + r.stderr).strip().splitlines()[0] if (r.stdout + r.stderr).strip() else ""
        except FileNotFoundError:
            return "absent"
    mani = json.load(open(os.path.join(REPO, "lake-manifest.json")))
    pkgs = {p["name"]: p.get("rev") for p in mani.get("packages", [])}
    mem = dict(l.split(":", 1) for l in open("/proc/meminfo"))
    du = shutil.disk_usage(REPO)
    return {
        "time": utc(), "head": sh("git", "rev-parse", "HEAD"), "tree": sh("git", "rev-parse", "HEAD^{tree}"),
        "branch": sh("git", "rev-parse", "--abbrev-ref", "HEAD"), "status_porcelain": sh("git", "status", "--porcelain"),
        "lean_toolchain_file": open(os.path.join(REPO, "lean-toolchain")).read().strip(),
        "lean": tool("lean", "--version"), "lake": tool("lake", "--version"), "cargo": tool("cargo", "--version"),
        "rustc": tool("rustc", "--version"), "python": sys.version.split()[0], "bwrap": tool("bwrap", "--version"),
        "zstd": tool("zstd", "--version"), "git": tool("git", "--version"), "make": tool("make", "--version"),
        "lake_manifest_revs": pkgs, "nproc": os.cpu_count(), "mem_total": mem["MemTotal"].strip(),
        "kernel": platform.release(), "disk_free_bytes": du.free, "loadavg": open("/proc/loadavg").read().strip(),
        "build_dir_bytes": int(sh("du", "-sb", "build").split()[0]) if os.path.isdir(os.path.join(REPO, "build")) else 0,
        "lean_bin": LEAN_BIN, "path": env_path,
        "lean_resolved": shutil.which("lean", path=env_path), "lake_resolved": shutil.which("lake", path=env_path),
        "lean_sha256": sha(shutil.which("lean", path=env_path) or ""), "lake_sha256": sha(shutil.which("lake", path=env_path) or ""),
        "config_vars": {v: os.environ.get(v) for v in CONFIG_VARS},
        "makefile_sha256": sha(os.path.join(REPO, "Makefile")),
        "replay_preflight_sha256": sha(os.path.join(REPO, "tools", "replay_preflight.py")),
        "runner_sha256": sha(os.path.abspath(__file__)), "registration": registration(),
    }


def descendants(root):
    kids = {}
    stats = {}
    for d in os.listdir("/proc"):
        if not d.isdigit():
            continue
        try:
            s = open(f"/proc/{d}/stat").read()
            rest = s[s.rindex(")") + 2:].split()
            ppid = int(rest[1]); ut, st = int(rest[11]), int(rest[12]); rss = int(rest[21]) * PAGE
            comm = s[s.index("(") + 1:s.rindex(")")]
        except (OSError, ValueError, IndexError):
            continue
        kids.setdefault(ppid, []).append(int(d))
        stats[int(d)] = (comm, ut + st, rss)
    out, todo = [], [root]
    while todo:
        p = todo.pop()
        if p in stats:
            out.append((p,) + stats[p])
        todo.extend(kids.get(p, []))
    return out


def make_children(pid):
    """CPU ticks of make's terminated, waited descendants (cutime + cstime of make), plus make's own."""
    try:
        s = open(f"/proc/{pid}/stat").read()
        r = s[s.rindex(")") + 2:].split()
        return int(r[11]) + int(r[12]) + int(r[13]) + int(r[14])
    except (OSError, ValueError, IndexError):
        return -1


def sys_jiffies():
    v = [int(x) for x in open("/proc/stat").readline().split()[1:]]
    idle = v[3] + v[4]
    return sum(v) - idle, sum(v)


def sampler(pid, done, f):
    f.write("time\tload1\tmem_avail_kb\tdisk_free_bytes\tnprocs\trss_total_bytes\tcpu_ticks_live\ttop_comm\ttop_rss_bytes"
            "\tmake_children_ticks\tsys_busy_jiffies\tsys_total_jiffies\n")
    while not done.is_set():
        try:
            mem = dict(l.split(":", 1) for l in open("/proc/meminfo"))
            ds = descendants(pid)
            top = max(ds, key=lambda x: x[3]) if ds else (0, "-", 0, 0)
            f.write("\t".join(map(str, [utc(), open("/proc/loadavg").read().split()[0], mem["MemAvailable"].split()[0],
                                         shutil.disk_usage(REPO).free, len(ds), sum(x[3] for x in ds),
                                         sum(x[2] for x in ds), top[1], top[3], make_children(pid), *sys_jiffies()])) + "\n")
            f.flush()
        except OSError:
            pass
        done.wait(SAMPLE)


def worktree_vs_head():
    """Content of the working tree against HEAD's tree, read after the run without git's stat cache: for every entry of
    `git ls-tree -r HEAD`, the git blob hash of the file on disk (regular files and their executable bit; symbolic
    links by their target), compared with the entry. Returns the number of entries, the mismatching paths, and
    tree_on_disk: the git tree id that the content on disk gives for those paths (mode from disk: symbolic link,
    executable or not), computed here without writing to the repository; it equals HEAD's tree exactly when every entry
    matches. A path missing on disk is left out of tree_on_disk."""
    out = subprocess.run(["git", "ls-tree", "-r", "-z", "HEAD"], cwd=REPO, capture_output=True, check=True).stdout
    entries, bad, disk = 0, [], {}
    for rec in out.split(b"\0"):
        if not rec:
            continue
        meta, path = rec.split(b"\t", 1)
        mode, kind, obj = meta.split(b" ")
        entries += 1
        p = os.path.join(REPO.encode(), path)
        try:
            if mode == b"120000":
                data = os.readlink(p)
                ok_mode = os.path.islink(p)
            else:
                if os.path.islink(p) or not os.path.isfile(p):
                    raise OSError("not a regular file")
                data = open(p, "rb").read()
                ok_mode = (mode == b"100755") == bool(os.stat(p).st_mode & 0o100)
            h = hashlib.sha1(b"blob %d\0" % len(data) + data).hexdigest().encode()
        except OSError:
            h, ok_mode = b"", False
        if kind != b"blob" or h != obj or not ok_mode:
            bad.append(path.decode("utf-8", "replace"))
        if h:
            dmode = b"120000" if os.path.islink(p) else (b"100755" if os.stat(p).st_mode & 0o100 else b"100644")
            disk[path] = (dmode, h)
    return {"entries": entries, "mismatch_count": len(bad), "mismatches": bad[:20], "tree_on_disk": git_tree(disk)}


def git_tree(files):
    """Git tree id of {path: (mode, hex blob id)}, as git write-tree would give it (entries sorted by name, a directory
    compared as its name followed by '/'), without writing any object."""
    sub, here = {}, []
    for path, (mode, h) in files.items():
        head, _, rest = path.partition(b"/")
        if rest:
            sub.setdefault(head, {})[rest] = (mode, h)
        else:
            here.append((head, head, mode, h))
    for name, inner in sub.items():
        here.append((name + b"/", name, b"40000", git_tree(inner).encode()))
    body = b"".join(m + b" " + n + b"\0" + bytes.fromhex(h.decode()) for _, n, m, h in sorted(here))
    return hashlib.sha1(b"tree %d\0" % len(body) + body).hexdigest()


def main():
    os.makedirs(OUT, exist_ok=True)
    before = identities()
    json.dump(before, open(os.path.join(OUT, "meta-before.json"), "w"), indent=1)
    if before["status_porcelain"] or before["head"] != EXPECT_HEAD:
        print("refusing: dirty tree or unexpected HEAD", file=sys.stderr)
        sys.exit(2)
    if not before["registration"]["matches_prereg_hashes"] or any(v is not None for v in before["config_vars"].values()):
        print("refusing: registration files differ from PREREG-HASHES.txt, or a configuration variable is set", file=sys.stderr)
        sys.exit(2)
    if before["lean_resolved"] != os.path.join(LEAN_BIN, "lean") or before["lake_resolved"] != os.path.join(LEAN_BIN, "lake"):
        print("refusing: lean or lake does not resolve to LEAN_BIN", file=sys.stderr)
        sys.exit(2)
    env = {**os.environ, "PATH": ENV_PATH}
    t0 = time.time()
    proc = subprocess.Popen(["make", "verify-all"], cwd=REPO, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                            stdin=subprocess.DEVNULL, env=env, start_new_session=True)
    open(os.path.join(OUT, "pids"), "w").write(f"runner {os.getpid()}\nmake {proc.pid}\nstart {utc(t0)} {t0:.3f}\n")
    watch = subprocess.Popen(["python3", "-I", "tools/replay_preflight.py", "watch", str(proc.pid),
                              os.path.join(OUT, "watch.log")], cwd=REPO, stdin=subprocess.DEVNULL,
                             stdout=open(os.path.join(OUT, "watch.out"), "w"), stderr=subprocess.STDOUT)
    done = threading.Event()
    sf = open(os.path.join(OUT, "samples.tsv"), "w")
    th = threading.Thread(target=sampler, args=(proc.pid, done, sf), daemon=True)
    th.start()
    with open(os.path.join(OUT, "raw.log"), "wb") as raw, open(os.path.join(OUT, "ts.log"), "wb") as ts:
        for line in proc.stdout:
            now = time.time()
            raw.write(line); raw.flush()
            ts.write(f"{now:.3f}\t".encode() + line); ts.flush()
    _, status, ru = os.wait4(proc.pid, 0)
    t1 = time.time()
    done.set(); th.join(); sf.close()
    try:
        watch.wait(timeout=180)
    except subprocess.TimeoutExpired:
        watch.terminate()
    after = {
        "start": utc(t0), "end": utc(t1), "start_epoch": round(t0, 3), "end_epoch": round(t1, 3),
        "wall_seconds": round(t1 - t0, 1), "exit_status": os.waitstatus_to_exitcode(status),
        "rusage_children": {"utime_s": round(ru.ru_utime, 1), "stime_s": round(ru.ru_stime, 1),
                            "maxrss_kb": ru.ru_maxrss, "majflt": ru.ru_majflt, "inblock": ru.ru_inblock,
                            "oublock": ru.ru_oublock, "nvcsw": ru.ru_nvcsw, "nivcsw": ru.ru_nivcsw},
        "head_after": sh("git", "rev-parse", "HEAD"), "tree_after": sh("git", "rev-parse", "HEAD^{tree}"),
        "worktree_after": worktree_vs_head(),
        "status_porcelain_after": sh("git", "status", "--porcelain"),
        "build_skipped_after": sorted(os.listdir(os.path.join(REPO, "build", "skipped")))
        if os.path.isdir(os.path.join(REPO, "build", "skipped")) else [],
        "disk_free_after": shutil.disk_usage(REPO).free, "watcher_exit": watch.returncode,
    }
    json.dump(after, open(os.path.join(OUT, "meta-after.json"), "w"), indent=1)


if __name__ == "__main__":
    main()
