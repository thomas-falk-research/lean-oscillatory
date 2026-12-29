# SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>
# SPDX-License-Identifier: Apache-2.0

"""Plot all held-out normalized-power residuals against the assumed model envelope."""
import argparse
import json
from pathlib import Path
import subprocess
import tempfile

from reportlab.graphics import renderPDF
from reportlab.graphics.shapes import Drawing, Rect, String
from reportlab.lib.colors import HexColor, Color


def make_plot(report, destination):
    width,height=740,422
    fig=Drawing(width,height)
    fig.add(Rect(0,0,width,height,fillColor=HexColor("#ffffff"),strokeColor=None))
    def label(x,y,t,size=10,color="#182b37",bold=False,anchor="start"):
        fig.add(String(x,y,t,fontName="Helvetica-Bold" if bold else "Helvetica",fontSize=size,
                       fillColor=HexColor(color),textAnchor=anchor))
    label(24,390,"Where the waveguide calibration misses",20,bold=True)
    label(24,370,"Signed distance beyond the predicted interval, in percentage points of normalized output power.")
    label(24,339,"SSH index",10,bold=True)
    label(427,350,"Output waveguide",10,bold=True,anchor="middle")
    left,step=110,54
    for d in range(11):
        label(left+d*step+24,333,str(d+1),10,bold=True,anchor="middle")
    for j,(r,idx) in enumerate((r,i) for r in report["runs"] for i in r["indices"]):
        y=303-30*j
        label(47,y+7,str(idx),11,bold=True,anchor="end")
        misses={m["detector_one_based"]:m for m in r["all_port_misses"] if m["column_index"]==idx}
        for d in range(1,12):
            x=left+(d-1)*step
            m=misses.get(d)
            if m:
                up=m["measured"]>m["physical_ticks"][1]/1e8
                interp=.28+.72*min(1,m["distance"]/.13)
                rgb=(.77,.30,.10) if up else (.13,.38,.63)
                color=Color(*(1-(1-z)*interp for z in rgb))
                delta=100*m["distance"]
                val=("+" if up else "-")+(f"{delta:.1f}" if delta>=.05 else "<0.1")
            else:
                color=HexColor("#eef2f1")
                val="in"
            chosen=r.get("detector_one_based")==d
            fig.add(Rect(x,y,48,23,fillColor=color,strokeColor=HexColor("#172327") if chosen else None,
                         strokeWidth=2 if chosen else 0))
            label(x+24,y+8,val,9,color="#ffffff" if m and m["distance"]>.09 else "#142430",
                  anchor="middle",bold=chosen)
    label(24,60,"Outlined cells are the six selected readings. The last two SSH settings received no plan.",11,bold=True)
    label(24,40,"49 of 88 readings fall outside the assumed intervals. Positive is above the upper bound, negative below the lower.")
    label(24,21,"Source: Yang et al., Figshare 24587775 v3, SSH. Retrospective same-array diagnostic. Assumed edge radius 2 per metre.",9)
    with tempfile.TemporaryDirectory() as tmp:
        pdf=Path(tmp)/"graph.pdf"
        renderPDF.drawToFile(fig,str(pdf))
        stem=Path(tmp)/"raster"
        subprocess.run(["pdftoppm","-r","135","-singlefile","-png",str(pdf),str(stem)],check=True)
        destination.write_bytes(stem.with_suffix(".png").read_bytes())


if __name__=="__main__":
    ap=argparse.ArgumentParser()
    ap.add_argument("report",type=Path)
    ap.add_argument("out",type=Path)
    args=ap.parse_args()
    make_plot(json.loads(args.report.read_text()),args.out)
