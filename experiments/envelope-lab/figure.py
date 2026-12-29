# SPDX-License-Identifier: Apache-2.0
"""Static scientific figure and tabulated samples. Arcs are piecewise linear."""
import csv
from fractions import Fraction as Q
from pathlib import Path
from record import finite,midpoint
from recheck import geometric
from fast import precision
from targets import require

def data():
    out=[]
    with precision():
        for j in range(-48,49):
            row=[j/32]
            for m in (8166,8167):
                x=Q(m,2)+Q(j,32)
                z=finite(4096,m,x)[0]
                g=geometric(4096,m,x)
                require(g.overlaps(z),"independent image")
                if not j%16:require(midpoint(4096,m,x).overlaps(z),"direct figure point")
                row.append(float(abs(z).mid()))
            out.append(row)
    return out

def draw(rows):
    textcolor="#172c3c"
    blue="#154e9a"
    rust="#b44122"
    svg=['<svg xmlns="http://www.w3.org/2000/svg" width="1000" height="526" viewBox="0 0 1000 526">',
         '<title>Opposite parity near the half-sample frequency</title>',
         '<desc>Even sample count cancels at the center. Odd sample count nearly doubles the continuous amplitude there. Both are one-period midpoint sums.</desc>',
         '<rect width="1000" height="526" fill="#ffffff"/>',
         f'<g font-family="DejaVu Sans,sans-serif" fill="{textcolor}">']
    def lab(x,y,v,size=15,anchor="start",color=textcolor,bold=False):
        wt="bold" if bold else "normal"
        svg.append(f'<text x="{x}" y="{y}" text-anchor="{anchor}" font-size="{size}" font-weight="{wt}" fill="{color}">{v}</text>')
    def line(x,y,a,b,color="#d4dfe3",width=1):
        svg.append(f'<line x1="{x}" y1="{y}" x2="{a}" y2="{b}" stroke="{color}" stroke-width="{width}"/>')
    def X(u):return 515+290*u
    def Y(v):return 425-3450*v
    lab(35,42,"One extra midpoint sample changes cancellation to reinforcement",24,bold=True)
    lab(35,73,"Sinusoidal phase excursion 4,096 rad    /    One centered period    /    Ideal complex signal",16)
    lab(37,115,"Normalized magnitude",16,bold=True)
    for i,name,color in [(0,"8,166 samples",blue),(1,"8,167 samples",rust)]:
        x=610+180*i
        line(x,109,x+29,109,color,4)
        lab(x+38,114,name,15,color=color)
    for j in range(5):
        y=Y(.02*j)
        line(80,y,950,y)
        lab(69,y+5,f"{.02*j:.2f}",14,"end")
    for j in range(-3,4):
        x=X(j/2)
        line(x,132,x,425,"#b2c5ce" if j==0 else "#e2eaed")
        lab(x,450,f"{j/2:g}".replace("-","−"),14,"middle")
    for i,color in [(1,blue),(2,rust)]:
        coords=" ".join(f"{X(row[0]):.3f},{Y(row[i]):.3f}" for row in rows)
        stroke='stroke-dasharray="9 5"' if i==1 else ''
        svg.append(f'<polyline points="{coords}" fill="none" stroke="{color}" stroke-width="3" {stroke}/>')
        for row in rows[::16]:
            x,y=X(row[0]),Y(row[i])
            svg.append(f'<circle cx="{x}" cy="{y}" r="4.3" fill="{color}"/>')
    lab(552,138,"0.08433",16,color=rust,bold=True)
    lab(515,382,"zero",15,"middle",blue,True)
    lab(515,482,"Offset from each record’s half-sample frequency  (cycles per period)",17,"middle")
    lab(515,511,"Computed values every 1/32 cycle. Dots mark values also checked by paired summation.",14,"middle","#4b6373")
    return "\n".join(svg+['</g></svg>'])+"\n"

if __name__=="__main__":
    rows=data()
    path=Path("results")
    with (path/"midpoint.csv").open("w") as f:
        csv.writer(f,lineterminator="\n").writerows([["offset","even","odd"]]+rows)
    (path/"midpoint.svg").write_text(draw(rows))
    print("97 offsets, 194 image checks, 14 direct checks")

