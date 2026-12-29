# SPDX-License-Identifier: Apache-2.0
"""Render an offline SVG of workbook rows and model errors with no plotting dependency."""
import json
from pathlib import Path

d = json.loads((Path(__file__).parent/'evidence/measured.json').read_text())
x = d['grid_vpi']
obs, theory = d['observations'], d['predicted']
colors = ['#2654a1', '#00776a', '#af420c', '#9c3488', '#555660']
names = ['Carrier', '+1', '−1', '+2', '−2']
out = ['<svg xmlns="http://www.w3.org/2000/svg" width="1000" height="678" viewBox="0 0 1000 678">',
       '<title>PM voltage sweep at an MZM index of 0.98 rad</title>',
       '<rect width="1000" height="678" fill="white"/>',
       '<g font-family="DejaVu Sans, sans-serif" font-size="15" fill="#192839">']


def text(x, y, label, size=15, color='#192839', align='start', weight='normal'):
    out.append(f'<text x="{x}" y="{y}" text-anchor="{align}" font-size="{size}" '
               f'font-weight="{weight}" fill="{color}">{label}</text>')


def line(x1, y1, x2, y2, color='#e2e8ec', stroke=1):
    out.append(f'<path d="M{x1:.2f} {y1:.2f} L{x2:.2f} {y2:.2f}" stroke="{color}" stroke-width="{stroke}"/>')


def pos(v):
    return 92+v*2030


text(35, 40, 'The same drive maximizes measured and predicted +1 power', 25, weight='bold')
text(36, 71, 'Strathclyde, Fig. 5a    /    Input power corrected for insertion loss    /    Dots are measurements', 16)
text(36, 110, 'Power (%)', 16, weight='bold')
for i in range(5):
    xx = 322+130*i
    line(xx, 104, xx+26, 104, colors[i], 3)
    text(xx+33, 110, names[i], 16, colors[i])
for y in range(0, 41, 10):
    line(92, 370-5.8*y, 954, 370-5.8*y)
    text(79, 375-5.8*y, str(y), align='end')
text(36, 412, 'Prediction minus measurement (percentage points)', 16, weight='bold')
for y in [-3, 0, 3]:
    yy = 508-17*y
    line(92, yy, 954, yy, '#eab9ab' if y else '#8995a2')
    text(79, yy+5, f'{y:+d}' if y else '0', align='end')
for y1, y2 in [(138,370), (436,583)]:
    line(pos(x[8]), y1, pos(x[8]), y2, '#769991', 1.5)
text(824, 170, '0.36688 Vπ', 15, colors[1], 'end', 'bold')
for i, color in enumerate(colors):
    for j in range(len(x)):
        xx, yy = pos(x[j]), 370-580*obs[j][i]
        if j:
            line(pos(x[j-1]),370-580*theory[j-1][i],xx,370-580*theory[j][i],color,2)
        for loc in (yy, 508-1700*(theory[j][i]-obs[j][i])):
            out.append(f'<circle cx="{xx:.2f}" cy="{loc:.2f}" r="5" stroke="white" fill="{color}">'
                       f'<title>{names[i]}, {x[j]:.6f} Vπ, measured {obs[j][i]:.6f}, '
                       f'model {theory[j][i]:.6f}</title></circle>')
text(201, 446, '+3.85', 14, colors[0], weight='bold')
for t in range(1,9):
    text(pos(t*.05),609,f'{t*.05:.2f}',align='middle')
text(520,637,'PM drive (rms voltage / Vπ)', 16, align='middle')
text(35,664,'U. Dammalapati (2025)  ·  10.15129/613fa5fb-54a5-48c9-b249-81045dc2f92f  ·  CC BY 4.0  ·  Model lines join computed grid points.',12)
print('\n'.join(out+['</g></svg>']))
