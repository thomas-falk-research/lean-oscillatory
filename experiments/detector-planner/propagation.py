# SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>
# SPDX-License-Identifier: Apache-2.0

"""Uniform entry enclosures for a finite Hermitian array."""
from fractions import Fraction as Q
from flint import arb, arb_mat, acb, acb_mat, ctx
from models import D


def ball(q):
    return arb(q.numerator)/q.denominator


def floorq(q):
    return q.numerator//q.denominator


def ceilq(q):
    return -floorq(-q)


def endpoints(lo,hi):
    return (max(0,int((lo*D).lower().floor().unique_fmpz())),
            min(D,int((hi*D).upper().ceil().unique_fmpz())))


def shifted(m):
    h=[row.copy() for row in m.h]
    shift=sum(h[i][i][0] for i in range(len(h)))/len(h)
    for i in range(len(h)):
        h[i][i]=(h[i][i][0]-shift,Q(0))
    return h


def click(p,eta,dark):
    return dark+(1-dark)*eta*p


def sensor(iv,eta,dark):
    return (floorq(D*click(Q(iv[0],D),eta[0],dark[0])),
            ceilq(D*click(Q(iv[1],D),eta[1],dark[1])))


def enclose(m,w,ports,h,local):
    t=sum(w)/2
    pad=w[1]*m.norm(m.rad)+(w[1]-t)*m.norm(h)
    a=acb_mat([[acb(ball(im*t),ball(-re*t)) for re,im in row] for row in h]).exp()
    epsilon=ball(pad)
    delta=None
    if local and pad:
        # Ordered products are bounded componentwise by nonnegative walk sums.
        # exp(B+E)-exp(B) includes every walk with at least one perturbation.
        weight=[[abs(x)+abs(y) for x,y in row] for row in h]
        baseline=arb_mat([[ball(t*u) for u in row] for row in weight])
        full=arb_mat([[ball(w[1]*(u+sum(m.rad[i][j]))) for j,u in enumerate(row)]
                      for i,row in enumerate(weight)])
        delta=full.exp()-baseline.exp()
    values=[]
    for s,d in ports:
        mag=abs(a[d,s])
        nominal=endpoints(mag**2,mag**2)
        radius=epsilon if delta is None else epsilon.min(delta[d,s].upper().max(0))
        full=endpoints((mag-radius).max(0)**2,(mag+radius)**2)
        values.append((full,nominal))
    return values


def window_job(task):
    ctx.prec=160
    ctx.threads=1
    models,w,ports,refined=task
    output=[]
    for m in models:
        h=shifted(m)
        base=enclose(m,w,ports,h,refined)
        if refined and w[1]>w[0]:
            parts=4
            width=(w[1]-w[0])/parts
            panels=[enclose(m,(w[0]+j*width,w[0]+(j+1)*width),ports,h,True) for j in range(parts)]
            base=[((max(iv[0],min(panel[i][0][0] for panel in panels)),
                    min(iv[1],max(panel[i][0][1] for panel in panels))),mid)
                  for i,(iv,mid) in enumerate(base)]
        output.append(base)
    return output
