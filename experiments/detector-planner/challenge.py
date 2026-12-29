# SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>
# SPDX-License-Identifier: Apache-2.0

"""Out-of-solver numerical challenge using realized Hermitian arrays and exact count laws in float64."""
import argparse
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction
import hashlib
import json
import multiprocessing
from pathlib import Path

import numpy as np


def value(s):
    return float(Fraction(s))


def vary(center, radius, index, rng):
    direction = (-1, 1, -1, 1)[index] if index < 4 else rng.uniform(-1, 1)
    return value(center) + direction * value(radius)


def matrix(spec, index, rng):
    h = np.diag([vary(c, r, index, rng) for c, r in spec["diagonal"]]).astype(complex)
    for i, j, x, y, r, e in spec["edges"]:
        h[i, j] = vary(x, r, index, rng) + 1j * vary(y, e, index, rng)
        h[j, i] = h[i, j].conjugate()
    return np.linalg.eigh(h)


def pick(bounds, fraction):
    lo, hi = map(value, bounds)
    return lo + fraction * (hi - lo)


def click_tail(rule, probs):
    k = rule["threshold"]
    m = rule["shots"][0]
    masses = []
    for p in probs:
        weights = np.array([1.])
        for _ in range(m):
            weights = np.convolve(weights, [1-p,p])
        masses.append(weights)
    weights = masses[0]
    if rule["kind"] == "paired":
        weights = np.convolve(weights, masses[1][::-1])
        k += m
    below, above = weights[:k].sum(), weights[k:].sum()
    total = below + above
    if abs(total-1) > 1e-11:
        raise ArithmeticError("realized count mass failed to normalize")
    return below/total, above/total


def sample(row):
    uid, req, report = row["id"], row["request"], row["report"]
    alpha = value(req["alpha"])
    designs = {k: report[k] for k in ("design", "nominal_baseline") if report.get(k)
               and report[k]["risk_ticks"] / 10**12 <= alpha}
    if not designs:
        return {"id": uid, "rules": {}}
    rng = np.random.default_rng(int.from_bytes(hashlib.sha256(uid.encode()).digest()[:8],"big"))
    records = {key: dict(worst=0., violations=0, realized_pairs=0) for key in designs}
    for draw in range(20):
        spectra = [matrix(model, draw, rng) for model in req["models"]]
        eta = pick(req["efficiency"], (0, 0, 1, 1)[draw] if draw<4 else rng.random())
        dark = pick(req["dark"], (0, 1, 0, 1)[draw] if draw<4 else rng.random())
        times = {tuple(str(Fraction(x)) for x in w): pick(w, (0, 1, 0, 1)[draw] if draw<4 else rng.random()) for w in req["windows"]}
        for key, rule in designs.items():
            errors = []
            for label, (evals,v) in enumerate(spectra):
                qs = []
                for s in rule["settings"]:
                    t = times[tuple(s["window"])]
                    src, det = s["source"], s["detector"]
                    amp = np.sum(v[det,:] * v[src,:].conj() * np.exp(-1j*t*evals))
                    p = abs(amp)**2
                    q = dark + (1-dark)*eta*p
                    for obs, name in ((p,"physical"),(q,"click")):
                        lo, hi = s[name][label]
                        if not lo/1e8-1e-12 <= obs <= hi/1e8+1e-12:
                            raise ArithmeticError((uid,key,name,label,obs,lo,hi))
                    qs.append(np.clip(q,0,1))
                below, above = click_tail(rule, qs)
                errors.append(float(below if label==rule["high_model"] else above))
            risk = max(errors)
            if key=="design" and risk > rule["risk_ticks"]/1e12 + 1e-11:
                raise ArithmeticError((uid, "claimed risk exceeded", draw, risk))
            rec = records[key]
            rec["realized_pairs"] += 1
            rec["violations"] += int(risk>alpha+1e-11)
            if risk >= rec["worst"]:
                rec.update(worst=risk, worst_draw=draw, errors=errors)
    return {"id":uid,"rules":records}


def drifting_detector(row):
    req, rule = row["request"], row["report"]["design"]
    t = sum(map(value,req["windows"][0]))/2
    # For the active source, coupling 1 exactly and dark 0. For the idle
    # source, set dark to half the active transfer. Reverse roles in model B.
    common_click = .5*np.sin(t)**2
    if not value(req["dark"][0]) <= common_click <= value(req["dark"][1]):
        raise ArithmeticError("drifting detector outside calibration")
    below, above = click_tail(rule,[common_click,common_click])
    return dict(id=row["id"],time=t,efficiency=.5,active_dark=0.,idle_dark=common_click,
                both_click_probabilities=common_click,errors=[below,above] if rule["high_model"]==0 else [above,below],
                setting_dependent_offset=True)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("evidence",type=Path)
    ap.add_argument("--workers",type=int,default=20)
    args=ap.parse_args()
    rows=[json.loads(line) for line in (args.evidence/"campaign.jsonl").read_text().splitlines()]
    with ProcessPoolExecutor(max_workers=args.workers,mp_context=multiprocessing.get_context("spawn")) as pool:
        results=list(pool.map(sample,rows))
    summary={}
    for key in ("design","nominal_baseline"):
        recs=[(r["id"],r["rules"][key]) for r in results if key in r["rules"]]
        uid, worst=max(recs,key=lambda r:r[1]["worst"])
        summary[key]=dict(cases=len(recs),case_failures=sum(r["violations"]>0 for _,r in recs),
                          realized_pairs=sum(r["realized_pairs"] for _,r in recs),
                          realized_failures=sum(r["violations"] for _,r in recs),worst_case=uid,worst=worst["worst"])
    report=dict(summary=summary,drift=drifting_detector(next(r for r in rows if r["id"]=="contrast")),cases=results)
    (args.evidence/"challenge.json").write_text(json.dumps(report,indent=2)+"\n")
    print(json.dumps({"summary":summary,"drift":report["drift"]}))


if __name__=="__main__":
    main()
