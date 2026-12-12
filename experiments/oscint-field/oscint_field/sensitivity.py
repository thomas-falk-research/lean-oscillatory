# SPDX-License-Identifier: Apache-2.0
"""Response perturbation budget for leaving the specified frequency neighborhood."""

from dataclasses import replace
from fractions import Fraction as Q
from flint import ctx
from .fit import suggest
from .inputs import check, number
from .proof import cover, Data, real


def radius(p, primary, margin=Q(1, 4), anchors=None, budget=60000):
    check(primary["status"] == "bounded", "main enclosure missing")
    delta = number(margin) / p.span
    check(delta > 0, "positive guard in cycles per span")
    trial = tuple(Q(k) for k in primary["witness_frequency"])
    sides = []
    for j, ((left, h), x) in enumerate(zip(p.bands, trial)):
        # Include the boundaries in the exclusion test. A degenerate face
        # can safely be widened inward by one part per thousand.
        for direction in [-1, 1]:
            if direction < 0:
                if x - delta < left:
                    continue
                interval = left, max(x - delta, left + (h - left) / 1000)
            else:
                if x + delta > h:
                    continue
                interval = min(x + delta, h - (h - left) / 1000), h
            sub = replace(p, bands=p.bands[:j] + (interval,) + p.bands[j + 1 :], gap=Q("1e-5"))
            f = (
                suggest(sub)[0]
                if anchors is None
                else tuple(number(u) for u in anchors[len(sides)])
            )
            a = cover(sub, f, budget=budget)
            b = cover(sub, f, "direct", budget)
            if a["status"] != "bounded" or b["status"] != "bounded":
                return {"status": "unresolved", "reason": "alternative band"}
            check(a["normalized_sse"] == b["normalized_sse"], "competitor mismatch")
            sides.append(
                dict(
                    index=j,
                    direction=direction,
                    witness=list(map(str, f)),
                    interval=list(map(str, interval)),
                    normalized_sse=a["normalized_sse"],
                    visited=[v["counts"]["visited"] for v in (a, b)],
                )
            )
    if not sides:
        return {"status": "unresolved", "reason": "guard covers the band"}
    with ctx.workprec(150):
        upper = real(Q(primary["normalized_sse"][1]))
        lower = real(min(Q(v["normalized_sse"][0]) for v in sides))
        out = {"guard_cycles_per_span": str(margin), "outside": sides}
        if not lower > upper:
            return dict(out, status="unresolved", reason="no positive margin")
        sd = Data(p).variance.sqrt()
        e = (lower.sqrt() - upper.sqrt()) * sd / 2
        budget_rounded = Q(int((e.lower() * 10**15).floor().unique_fmpz()), 10**15)
        if not budget_rounded > 0:
            return dict(out, status="unresolved", reason="margin too small")
        return dict(
            out,
            status="separated",
            strict_weighted_rms_limit=str(budget_rounded),
            frequency_radius=str(delta),
            axis_unit=p.units[0],
            value_unit=p.units[1],
        )
