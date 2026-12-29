# SPDX-License-Identifier: Apache-2.0
"""Primary compact check. Uses only Python integers and Fractions."""
from fractions import Fraction as Q
from functools import lru_cache
from math import gcd,isqrt
from miller import S,ERR,bound_pi,icbrt,pair,row,weights
from targets import cases,B0,radius,require

U=10**18
def ceil(a,b):
    return -((-a)//b)

@lru_cache(maxsize=40000)
def penalty(j,d):
    q=icbrt(U**3*j*j//(d*d))
    return q*B0.numerator//B0.denominator

@lru_cache(maxsize=500000)
def value(j,m,d):
    a,b=pair(j,m,d)
    q=isqrt(a*a+b*b)+1
    return ceil(j*U*q,d*S*S)+1-penalty(j,d)

def vertex(j,m,d):
    g=gcd(j,m,d)
    return value(j//g,m//g,d//g)

def compact(i):
    c=cases[i]
    site=i==2
    bt, bx=Q(c.t), Q(c.x)
    threshold=int(U*Q(c.barrier))
    require(Q(threshold,U)<Q(c.low) and 125*2*ERR*U<1,"threshold")
    d=4
    lo,hi=[(0,64),(64,125),(0,125)][i]
    active=[]
    for j in range(lo*d,hi*d):
        left=0 if j<64*d else j-10*d
        right=j+1+10*d
        if site: active.extend((j,m*d) for m in range(ceil(left,d),right//d+1))
        else: active.extend((j,m) for m in range(left,right))
    start=len(active)
    total=Q(0)
    ins=0
    dim=1 if site else 2
    print(c.name, "denominator, cells, below, inner, split")
    while active:
        require(d<=2**21,"remaining cells")
        children=[]
        below=inside=0
        for j,m in active:
            # G=t F, |G_tt| <= 2+t/2, |G_xx| <= 10t/3.
            tol=ceil(U*(12*d+(3 if site else 23)*(j+1)),48*d**3)
            cut=threshold-tol
            if (vertex(j,m,d)<cut and vertex(j+1,m,d)<cut and
                (site or (vertex(j,m+1,d)<cut and vertex(j+1,m+1,d)<cut))):
                below+=1
            elif (j>=(bt-radius)*d and j+1<=(bt+radius)*d and
                  m>=(bx-radius)*d and m+int(not site)<=(bx+radius)*d):
                inside+=1
            else:
                children.extend((2*j+k,2*m+l) for k in (0,1) for l in range(dim))
        split=len(children)//(2**dim)
        require(len(active)==below+inside+split,"lost cell")
        print(d,len(active),below,inside,split)
        total+=Q(below+inside,d**dim)
        ins+=inside
        active=children
        d*=2
    require(total==Q(start,4**dim) and ins>0,"tiling")
    print("covered",total,"inside",ins,"vertices so far",value.cache_info().misses)

if __name__=="__main__":
    bound_pi()
    for i in [2,0,1]:
        compact(i)
    print("All compact inequalities passed")

