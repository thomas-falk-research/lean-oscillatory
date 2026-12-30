# SPDX-License-Identifier: Apache-2.0
"""Static figure for the reading copy. Plot distance from the best affine drift."""

from fractions import Fraction as Q
import csv
import json
from pathlib import Path
import sys
from xml.sax.saxutils import escape


def draw(out):
    ref = json.loads((out / "designs.json").read_text())["peg-rival"]
    with (out / "peg-rival.csv").open() as f:
        grid = list(csv.DictReader(f))
    line = ref["affine_at_threshold"]
    points = []
    for i, r in enumerate(grid):
        t = Q(r["axis"])
        h = Q(line["intercept"]) + (t - Q(line["origin"])) * Q(line["slope"])
        d = Q(r["first"]) - Q(r["second"]) - h
        assert abs(d) <= 2 * Q(ref["threshold"]) + Q(r["base"])
        points.append((float(t) - 2450000, float(d), i in ref["indices"]))
    navy = "#172c3c"
    muted = "#445f72"
    teal = "#006c70"
    orange = "#b04318"
    gridcolor = "#dce4e8"
    svg = [
        '<svg xmlns="http://www.w3.org/2000/svg" width="1000" height="526" viewBox="0 0 1000 526" role="img"><title>51 Peg model discrimination</title><desc>Three observations attain the extreme residuals after removing linear drift. The threshold for these two curves is 42.39 metres per second.</desc><rect width="1000" height="526" fill="white"/><g font-family="DejaVu Sans, sans-serif">'
    ]

    def label(x, y, t, size=14, color=navy, anchor="start", bold=False):
        svg.append(
            f'<text x="{x}" y="{y}" text-anchor="{anchor}" font-size="{size}" fill="{color}" font-weight="{700 if bold else 400}">{escape(t)}</text>'
        )

    def segment(x, y, x1, y1, color=gridcolor, width=1, dash="none"):
        svg.append(
            f'<line x1="{x:.2f}" x2="{x1:.2f}" y1="{y:.2f}" y2="{y1:.2f}" stroke="{color}" stroke-width="{width}" stroke-dasharray="{dash}"/>'
        )

    label(
        34,
        35,
        "51 Peg  /  Three dates preserve the full grid’s separation threshold",
        23,
        bold=True,
    )
    label(
        34,
        62,
        "Difference between the 4.2310 d and 4.2906 d fits after removing the best affine drift, in m/s",
        16,
        muted,
    )

    def x(t):
        return 84 + (t - 750) * 855 / 1500

    def y(v):
        return 212 - v * 1.10

    for v in [-80, -40, 0, 40, 80]:
        segment(83, y(v), 942, y(v), muted if not v else gridcolor)
        label(68, y(v) + 5, str(v), 13, muted, "end")
    for t in (800, 1000, 1200, 1400, 1600, 1800, 2000, 2200):
        label(x(t), 345, str(t), 13, muted, "middle")
    lim = ref["threshold_approx"] * 2 + 1e-11
    for v in (-lim, lim):
        segment(83, y(v), 942, y(v), teal, 1.4, "5 5")
    label(940, 103, f"±{lim:.2f} m/s", 14, teal, "end", True)
    for t, v, active in sorted(points, key=lambda a: a[2]):
        a, b = x(t), y(v)
        if active:
            svg.append(f'<path d="M {a:.2f} {b - 7:.2f} l 7 7 -7 7 -7 -7 Z" fill="{orange}"/>')
            label(a, b + (-13 if v > 0 else 21), f"{t:.1f}", 13, orange, "middle", True)
        else:
            svg.append(f'<circle cx="{a:.2f}" cy="{b:.2f}" r="3.5" fill="{muted}" opacity="0.76"/>')
    label(
        512,
        370,
        "Julian date minus 2,450,000   ·   Diamonds mark the selected dates",
        14,
        muted,
        "middle",
    )
    segment(34, 390, 966, 390)
    label(34, 419, "Individual error threshold", 15, muted, bold=True)
    label(34, 454, f"{ref['threshold_approx']:.2f} m/s", 25, teal, bold=True)
    label(360, 419, "Minimum allowance for the three measured velocities", 15, muted, bold=True)
    label(
        360,
        454,
        f"{ref['first_selected_observed_min_bound']:.2f} m/s   ·   4.2310 d",
        19,
        navy,
        bold=True,
    )
    label(
        667,
        454,
        f"{ref['second_selected_observed_min_bound']:.2f} m/s   ·   4.2906 d",
        19,
        navy,
        bold=True,
    )
    label(
        34,
        497,
        "Retrospective test on 46 candidate dates. Each curve may absorb its own offset and slope.",
        15,
        muted,
    )
    svg.append("</g></svg>")
    (out / "field.svg").write_text("\n".join(svg) + "\n")


if __name__ == "__main__":
    draw(Path(sys.argv[1]))
