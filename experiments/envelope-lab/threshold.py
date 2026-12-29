# SPDX-License-Identifier: Apache-2.0
"""Smallest positive integer sufficient thresholds from the bounds in this packet."""
from fractions import Fraction as Q
from targets import cases,require

BUP=Q("0.674885096430477496520177041789893570709034381")

def first(epsilon,lo,b,c):
    def ok(t):
        rhs=epsilon*t-c
        return rhs>=0 and rhs**3>=b**3*t*t
    hi=lo
    while not ok(hi):
        hi*=2
    low=lo-1
    while hi>low+1:
        m=(hi+low)//2
        if ok(m):hi=m
        else:low=m
    require(ok(hi) and (hi==lo or not ok(hi-1)),"threshold")
    return hi

def choices(e):
    require(isinstance(e,(int,Q)) and 0<e<1,"target in (0,1)")
    all0,late,sites=[first(e,start,BUP,Q(c.low)+Q("1e-44")) for start,c in zip((1,64,1),cases)]
    prior=first(e,64,Q(".675"),Q(".59"))
    return prior,all0,late,min(all0,late),sites

if __name__=="__main__":
    import sys
    for raw in sys.argv[1:] or [".2",".1",".05",".01",".001"]:
        print(raw,*choices(Q(raw)))
