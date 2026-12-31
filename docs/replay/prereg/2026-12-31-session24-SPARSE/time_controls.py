# SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>
# SPDX-License-Identifier: Apache-2.0
"""Exercise the actual registration's timestamp calculations before launch."""
import calendar
import datetime
from pathlib import Path
import re
import subprocess
import time

root = Path(__file__).resolve().parent
strict = (root/"strict.py").read_text()
strict = strict[strict.index("    m = re.search(r\"^Time stamp:"):strict.index("\nlaunch = ")]
s = compile("def parse(txt, tok):\n" + strict + "\n", "strict.py", "exec")
exec(s)
binding = (root/"binding.py").read_text()
binding = binding[binding.index("    for i, t in enumerate([\"freetsa\""):binding.index("    if b[4:]")]
exec(compile("def window(b, ts):\n    p = []\n"+binding+"    return p\n", "binding.py", "exec"))


def stamps(instant):
    return [""] + [f"{authority}: Verification: OK; Time stamp: {instant} GMT"
                   for authority in ("freetsa", "digicert", "sectigo")]


def check(ok, label):
    if not ok:
        raise ValueError(label)
    print("ok", label)


epoch = datetime.datetime(2026,12,31,8,26,5)
for when, inside in (("08:26:04.999",False), ("08:26:05",True), ("08:26:05.001",True),
                     ("08:41:05",True), ("08:41:05.000001",False), ("08:41:05.1234567",False)):
    text = f"Dec 31 {when} 2026"
    errors = window(stamps(text),epoch)
    check(len(errors) == (0 if inside else 3), f"15 minute window at {when}, accepted={inside}")
for when in ("08:26:58", "08:26:58.023", "08:26:58.999999"):
    v=[]
    parse(f"Time stamp: Dec 31 {when} 2026 GMT\n",v)
    n=calendar.timegm((2026,12,31,8,26,58))
    check(n <= v[0] < n+1, f"strict launch bound at {when}")
for bad in ("08:26:58.", "08:26:58.1234567", "08:26:58.1x"):
    v=[]
    parse(f"Time stamp: Dec 31 {bad} 2026 GMT\n",v)
    check(v == [None], "invalid stamp rejected " + bad)
n = 0
for man in Path("stamps").glob("2*/manifest.txt"):
    d = man.parent
    ts = datetime.datetime.strptime(d.name[:16], "%Y%m%dT%H%M%SZ")
    rows = [""]
    for signer in ("freetsa","digicert","sectigo"):
        raw = subprocess.check_output(["openssl","ts","-reply","-text","-in",d/(signer+".tsr")],
                                      stderr=subprocess.PIPE,text=True)
        txt, = [l for l in raw.splitlines() if l.startswith("Time stamp:")]
        v = []
        parse(txt,v)
        rows.append(signer + ": Verification: OK; " + txt)
        if not 0 <= v[0] - calendar.timegm(ts.utctimetuple()) <= 900:
            raise ValueError(d)
        n += 1
    if window(rows,ts):
        raise ValueError(d)
check(n == 207, f"subject timestamp forms and windows, {n} tokens")
