# SPDX-License-Identifier: Apache-2.0
"""Independent compact exclusion. No import from the Miller implementation."""
from flint import arb as R, arb_mat, ctx
from fractions import Fraction as Q
from functools import lru_cache
from collections import defaultdict
from time import sleep
from targets import cases,require,radius

@lru_cache(maxsize=1)
def rule():
    n=308
    pi=R.pi()
    y=3*pi/8
    rem=8*(125*y.sinh()+135*y).exp()/2**(2*n)
    require(rem<R("1e-32"),"quadrature error")
    rows=[]
    for k in range(n):
        node,w=R.legendre_p_root(n,k,weight=True)
        a=pi*(1+node)/2
        rows.append((a,a.cos(),w/2))
    return rows,rem

@lru_cache(maxsize=900)
def row(t):
    r=R(t.numerator)/t.denominator
    e=[(c*w,s*w) for _,p,w in rule()[0] for s,c in [(r*p).sin_cos()]]
    return [v for v,w in e],[w for v,w in e]

@lru_cache(maxsize=950)
def col(x):
    r=R(x.numerator)/x.denominator
    return [(u*r).cos() for u,_,_ in rule()[0]]

def values(d,needed):
    # Evaluate sparse groups in thin rectangular blocks.
    rem=rule()[1]
    result={}
    ii=sorted(needed)
    for k in range(0,len(ii),24):
        sl=ii[k:k+24]
        js=sorted(set.union(*(needed[i] for i in sl)))
        a,b=zip(*(row(Q(i,d)) for i in sl))
        z=arb_mat([col(Q(j,d)) for j in js]).transpose()
        re,im=arb_mat(a)*z,arb_mat(b)*z
        inv={j:u for u,j in enumerate(js)}
        for w,i in enumerate(sl):
            for j in needed[i]:
                u=inv[j]
                result[i,j]=(re[w,u]**2+im[w,u]**2).abs_upper().sqrt()+rem
        if k%240==0: sleep(.008)
    return result

def exclude(case):
    site=case.name=="sites"
    first,last={"all":(1,192),"late":(192,375),"sites":(1,375)}[case.name]
    at,ax=Q(case.t),Q(case.x)
    d=3
    # Cover by a rectangle, with extra cells on the large-frequency side.
    active=[]
    for i in range(first,last):
        js=range(0,136*d,d) if site else (range(74*d) if first==1 else range(54*d,135*d))
        active.extend((i,j) for j in js)
    original=len(active)
    length=Q(0)
    inside=0
    dim=1 if site else 2
    print(case.name,"spacing denominator, cells, below, inner, split")
    while active:
        require(d<2_000_000,"unresolved cells")
        need=defaultdict(set)
        for i,j in active:
            for k in [i,i+1]:
                need[k].add(j)
                if not site: need[k].add(j+1)
        vals=values(d,need)
        err={}
        for i in need:
            t=R(i)/d
            # Strictly downward-rounded coarse b. Also lower the level independently.
            b=R(".67488509643047")
            h=R(case.barrier)-R("2e-13")
            r=t.root(3)
            for j in need[i]:
                vals[i,j]=vals[i,j]-b/r-h/t
            err[i]=(R(1)/2+4*b/(9*t*t*r)+2*h/t**3+
                    (0 if site else R.pi()**2/3))/(8*d*d)
        children=[]
        excluded=kept=0
        for i,j in active:
            if all(vals[u,v]+err[i]<0 for u in (i,i+1) for v in range(j,j+dim)):
                excluded+=1
            elif (at-radius<=Q(i,d) and Q(i+1,d)<=at+radius and
                  ax-radius<=Q(j,d) and Q(j+dim-1,d)<=ax+radius):
                kept+=1
            else:
                children.extend((3*i+u,3*j+v) for u in range(3) for v in range(1 if site else 3))
        require((len(active)-kept-excluded)*3**dim==len(children),"children")
        length+=Q(excluded+kept,d**dim)
        inside+=kept
        print(d,len(active),excluded,kept,len(children)//3**dim)
        d*=3
        active=children
    require(length==Q(original,3**dim) and inside>0,"tiling")
    print("covered",length,"inside",inside)

if __name__=="__main__":
    with ctx.workprec(88):
        require((R(1)/3).root(3)**2*((R(1)/3).root(3)-R(".6748"))<R(".02"),"small t")
        for c in cases: exclude(c)
        print("Independent compact search passed")

