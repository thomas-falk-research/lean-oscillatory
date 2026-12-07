# SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>
# SPDX-License-Identifier: Apache-2.0

"""Finite-count decisions and lower witnesses for the specified action menu."""
from fractions import Fraction as Q
from functools import lru_cache
from flint import arb
from models import D
from propagation import ball, floorq, ceilq, sensor, click

RISK_SCALE=10**12


def upper_risk(num,den):
    return (num*RISK_SCALE+den-1)//den


@lru_cache(maxsize=192)
def tails(n,q):
    """Numerators of P[X>=k] at integer q/D, all over D^n."""
    den=D**n
    if q==D:
        return (den,)*(n+1)+(0,)
    out=[den]
    weight=(D-q)**n
    for j in range(n+1):
        out.append(out[-1]-weight)
        if j<n:
            weight=weight*(n-j)*q//((j+1)*(D-q))
    return tuple(out)


def threshold(n,low,high):
    # At the crossing the two monotone tail errors exchange order.
    den=D**n
    lo=tails(n,low)
    hi=tails(n,high)
    left,right=0,n+1
    while left<right:
        mid=(left+right)//2
        if lo[mid]<=den-hi[mid]:
            right=mid
        else:
            left=mid+1
    k=min({left,max(0,left-1)},key=lambda k:(max(lo[k],den-hi[k]),k))
    return k,upper_risk(lo[k],den),upper_risk(den-hi[k],den)


def single_options(rows,nominal=False):
    key="point" if nominal else "click"
    for i,row in enumerate(rows):
        a,b=row[key]
        if a[0]>b[1]:
            high=0
        elif b[0]>a[1]:
            high=1
        else:
            continue
        boxes=(a,b)
        yield boxes[1-high][1],boxes[high][0],(i,),high


def frontier(options):
    # For the same count statistic, a smaller low endpoint and larger high
    # endpoint can only decrease the worse of the two error bounds.
    by_low={}
    for lo,hi,actions,high in options:
        if lo not in by_low or hi>by_low[lo][1]:
            by_low[lo]=(lo,hi,actions,high)
    kept=[]
    for item in sorted(by_low.values()):
        if not kept or item[1]>kept[-1][1]:
            kept.append(item)
    return sorted(kept,key=lambda item:item[2])


def single_rule(options,n):
    best=None
    for lo,hi,actions,high in options:
        k,fp,fn=threshold(n,lo,hi)
        risk=max(fp,fn)
        if best is None or risk<best["risk_ticks"]:
            best=dict(kind="single",actions=list(actions),shots=[n],high_model=high,
                      threshold=k,error_ticks=([fn,fp] if high==0 else [fp,fn]),risk_ticks=risk)
    return best


def single(rows,n,nominal=False):
    return single_rule(single_options(rows,nominal),n)


def contrast(row,other,model,gmin,gmax):
    a,b=row["physical"][model],other["physical"][model]
    lo,hi=a[0]-b[1],a[1]-b[0]
    return lo*(gmin if lo>=0 else gmax),hi*(gmax if hi>=0 else gmin)


def pair_options(rows,eta,dark):
    gl=floorq(D*eta[0]*(1-dark[1]))
    gh=ceilq(D*eta[1]*(1-dark[0]))
    groups={}
    for i,row in enumerate(rows):
        groups.setdefault(row["detector"],[]).append(i)
    for indices in groups.values():
        for pos,i in enumerate(indices):
            for j in indices[pos+1:]:
                ca=contrast(rows[i],rows[j],0,gl,gh)
                cb=contrast(rows[i],rows[j],1,gl,gh)
                if ca[0]>cb[1]:
                    yield cb[1],ca[0],(i,j),0
                elif cb[0]>ca[1]:
                    yield ca[1],cb[0],(i,j),1


def pair_rule(options,n):
    m=n//2
    if not m:
        return None
    scale=D**2
    best_margin=0
    candidate=None
    for low,upper,(i,j),high in options:
        lo,hi=m*low,m*upper
        k0=(hi+lo+scale)//(2*scale)
        for k in (k0,k0+1):
            # Integer statistic X_i-X_j: high-model error is <= k-1.
            a,b=k*scale-lo,hi-(k-1)*scale
            margin=min(a,b)
            if -m<=k<=m and margin>best_margin:
                best_margin=margin
                candidate=(i,j,k,high,a,b)
    if candidate is None:
        return None
    i,j,k,high,a,b=candidate
    def hoeffding(margin):
        v=(-ball(Q(margin**2,scale**2*m))).exp()
        return min(RISK_SCALE,int((v*RISK_SCALE).upper().ceil().unique_fmpz()))
    fp,fn=hoeffding(a),hoeffding(b)
    return dict(kind="paired",actions=[i,j],shots=[m,m],high_model=high,threshold=k,
                error_ticks=([fn,fp] if high==0 else [fp,fn]),risk_ticks=max(fp,fn))


def paired(rows,n,eta,dark):
    return pair_rule(pair_options(rows,eta,dark),n)


def under_budget(options,rule,n,alpha,step):
    options=frontier(options)
    if not options:
        return None
    best=None
    for shots in range(n-n%step,0,-step):
        choice=rule(options,shots)
        if choice and (best is None or choice["risk_ticks"]<best["risk_ticks"]):
            best=choice
            if best["risk_ticks"]<=alpha*RISK_SCALE:
                break
    return best


def obstacles(rows,eta,dark,n,alpha):
    # Center H/time, variable instrument. Every point inside an inner interval
    # is attained on a continuous path between the two corners of the readout box.
    collisions=0
    affinity=D
    worst_action=None
    for i,row in enumerate(rows):
        inner=[]
        for lo,hi in row["center_physical"]:
            inner.append((ceilq(D*click(Q(hi,D),eta[0],dark[0])),
                          floorq(D*click(Q(lo,D),eta[1],dark[1]))))
        if max(x[0] for x in inner)<=min(x[1] for x in inner):
            collisions+=1
        a,b=row["point"]
        rho=(arb(a[0]*b[0]).sqrt()+arb((D-a[1])*(D-b[1])).sqrt())
        lb=max(0,int(rho.lower().floor().unique_fmpz()))
        if worst_action is None or lb<affinity:
            affinity,worst_action=lb,i
    factor=Q(affinity,D)**(2*n)
    bound=(1-(1-ball(factor)).max(0).sqrt())/2
    return dict(single_setting_collisions=collisions,menu_size=len(rows),
                affinity_floor_ticks=affinity,least_affinity_action=worst_action,
                minimax_error_lower_ticks=max(0,int((bound*RISK_SCALE).lower().floor().unique_fmpz())),
                budget_impossible=factor>4*alpha*(1-alpha))
