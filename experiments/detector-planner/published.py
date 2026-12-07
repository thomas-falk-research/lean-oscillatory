# SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>
# SPDX-License-Identifier: Apache-2.0

"""Retrospective power-meter diagnostic on Yang et al.'s published SSH array (Fig. 3)."""
import argparse
from fractions import Fraction as Q
import hashlib
import json
import os
from pathlib import Path
import subprocess
import tempfile
import numpy as np
import openpyxl

HERE=Path(__file__).resolve().parent
DIGEST="b24a9063fdd7f3d8c0ae7f02def5b0b460dd2b4221c03ee16501b67cbd10b2f9"


def array(t):
    matrix=np.zeros((11,11))
    for j in range(10):
        matrix[j,j+1]=matrix[j+1,j]=84.8+float(t)*(-1)**j
    ev,vec=np.linalg.eigh(matrix)
    return abs(vec@(np.exp(-1j*.024*ev)*vec[-1,:]))**2


def hardware(label,t):
    return dict(label=label,diagonal=[[0,0] for _ in range(11)],
                edges=[[j,j+1,str(Q("84.8")+t*(-1)**j),0,2,0] for j in range(10)])


def run(book,out,python):
    if hashlib.sha256(book.read_bytes()).hexdigest()!=DIGEST:
        raise ValueError("unexpected published workbook")
    wb=openpyxl.load_workbook(book,read_only=True,data_only=True)
    data=list(wb["SSH"].values)
    if list(data[0])!=list(range(20)) or len(data)!=12:
        raise ValueError("unexpected SSH layout")
    powers=np.array(data[1:],dtype=float)
    if np.max(abs(powers.sum(axis=0)-1))>1e-12:
        raise ValueError("worksheet is not column-normalized")
    grid=[Q(n,4) for n in range(-320,321)]
    bank=np.array([array(t) for t in grid])
    fits={i:grid[int(np.argmin(((bank-powers[:,i])**2).sum(axis=1)))] for i in range(0,20,2)}
    tt={i:(fits[i-1]+fits[i+1])/2 for i in range(1,18,2)}
    runs=[]
    with tempfile.TemporaryDirectory() as temp:
        for a,b in [(1,17),(3,15),(5,13),(7,11)]:
            q=dict(schema="oscint-placement/1",models=[hardware(str(a),tt[a]),hardware(str(b),tt[b])],
                   unit="m",ports=[[10,j] for j in range(11)],windows=[["3/125","3/125"]],
                   launches=96,alpha="1/20",policy="single",efficiency=[1,1],dark=[0,0])
            path=Path(temp)/"request.json"
            path.write_text(json.dumps(q))
            result=json.loads(subprocess.check_output([python,str(HERE/"planner.py"),str(path),"--audit"],text=True))
            report_path=Path(temp)/"report.json"
            report_path.write_text(json.dumps(result))
            replay=json.loads(subprocess.check_output([python,str(HERE/"verify.py"),str(path),str(report_path)],text=True))
            rec=dict(indices=[a,b],request=q,report=result,verification=replay)
            misses=[]
            for row in result["menu"]:
                for j,idx in enumerate((a,b)):
                    y=float(powers[row["detector"],idx])
                    lo,hi=row["physical"][j]
                    distance=max(lo/10**8-y,y-hi/10**8,0.)
                    if distance>0:
                        misses.append(dict(column_index=idx,detector_one_based=row["detector"]+1,
                                           measured=y,physical_ticks=[lo,hi],distance=distance))
            rec.update(all_port_observations=2*len(result["menu"]),all_port_misses=misses,
                       device_check="OBSERVED_POWER_OUTSIDE_ASSUMED_ENVELOPE" if misses else "WITHIN_BANDS")
            if result["status"]=="PLAN":
                rule=result["design"]
                row=rule["settings"][0]
                d=row["detector"]
                readings=[float(powers[d,i]) for i in (a,b)]
                rec.update(detector_one_based=d+1,measured=readings,
                           selected_cells=[f"{openpyxl.utils.get_column_letter(i+1)}{d+2}" for i in (a,b)],
                           in_model_interval=[lo/10**8<=y<=hi/10**8 for y,(lo,hi) in zip(readings,row["physical"])],
                           analog_on_predicted_side=[(y>=rule["threshold"]/rule["shots"][0])==(j==rule["high_model"])
                                                     for j,y in enumerate(readings)])
            runs.append(rec)
    report=dict(version="10.6084/m9.figshare.24587775.v3",sha256=DIGEST,worksheet="SSH",range="A1:T12",
                trained_indices=list(fits),effective_offsets={i:str(t) for i,t in fits.items()},
                test_offsets={i:str(t) for i,t in tt.items()},candidate_offset_grid="[-80,80] by 1/4 m^-1",
                setting="24 mm; launch at physical port 11; final normalized power; no photon counts",
                assumed_edge_radius_per_m=2,runs=runs)
    out.write_text(json.dumps(report,indent=2)+"\n")
    print([(r["indices"],r["report"]["status"],r.get("in_model_interval"),r.get("analog_on_predicted_side")) for r in runs])


if __name__=="__main__":
    ap=argparse.ArgumentParser()
    ap.add_argument("book",type=Path);ap.add_argument("out",type=Path)
    ap.add_argument("--flint-python",required=True)
    args=ap.parse_args()
    run(args.book,args.out,args.flint_python)
