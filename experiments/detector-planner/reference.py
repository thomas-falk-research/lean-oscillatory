# SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>
# SPDX-License-Identifier: Apache-2.0

"""Independent exact-rational midpoint walks and direct count-tail checks."""
from fractions import Fraction as F
from math import comb, factorial, isqrt, lcm

SCALE=10**8
PREC=10**30


def floor(q):
    return q.numerator//q.denominator


def ceil(q):
    return -floor(-q)


def root(q):
    a=isqrt(floor(q*PREC**2))
    return F(a,PREC), F(a+1,PREC)


def positive_walk(entries,n,s,d):
    # Rational finite walks plus a geometric remainder for one nonnegative entry.
    rows=[F(0)]*n
    for i,j,x in entries:
        rows[i]+=x
    x=max(rows)
    k=0
    while k+2<=x or x**(k+1)/factorial(k+1)/(1-x/(k+2))>=F(1,10**28):
        k+=1
    radius=x**(k+1)/factorial(k+1)/(1-x/(k+2))
    base=lcm(*(v.denominator for _,_,v in entries))
    weights=[(i,j,int(v*base)) for i,j,v in entries if v]
    vec=[int(i==s) for i in range(n)]
    acc,den=vec[d],1
    for order in range(1,k+1):
        nxt=[0]*n
        for i,j,w in weights:
            nxt[i]+=w*vec[j]
        vec=nxt
        acc,den=acc*(order*base)+vec[d],den*(order*base)
    return F(acc,den),F(acc,den)+radius


def physical_bounds(model,window,s,d,local=False):
    # Reconstruct -i*t*(H - trace(H)/n I) from the wire representation.
    n=len(model["diagonal"])
    a,b=map(F,window)
    t=(a+b)/2
    diag=[F(x[0]) for x in model["diagonal"]]
    shift=sum(diag)/n
    rownorm=[abs(x-shift) for x in diag]
    radii=[F(x[1]) for x in model["diagonal"]]
    entries=[(i,i,F(0),-(v-shift)*t) for i,v in enumerate(diag)]
    abs0=[(i,i,t*abs(v-shift)) for i,v in enumerate(diag)]
    abs1=[(i,i,b*(abs(v-shift)+radii[i])) for i,v in enumerate(diag)]
    for i,j,u,v,r,e in model["edges"]:
        u,v,r,e=map(F,(u,v,r,e))
        entries.extend([(i,j,t*v,-t*u),(j,i,-t*v,-t*u)])
        for ii,jj in ((i,j),(j,i)):
            abs0.append((ii,jj,t*(abs(u)+abs(v))))
            abs1.append((ii,jj,b*(abs(u)+abs(v)+r+e)))
        for p in (i,j):
            rownorm[p]+=abs(u)+abs(v)
            radii[p]+=r+e
    norm=max(rownorm)
    x=t*norm
    k=0
    while True:
        if k+2>x:
            tail=x**(k+1)/factorial(k+1)/(1-x/(k+2))
            if tail<F(1,10**28):
                break
        k+=1
    den=lcm(*(z.denominator for _,_,u,v in entries for z in (u,v)))
    terms=[(i,j,int(u*den),int(v*den)) for i,j,u,v in entries if u or v]
    v=[(int(i==s),0) for i in range(n)]
    detectors=range(n) if d is None else (d,)
    accumulators=[v[j] for j in detectors]
    bot=1
    for j in range(1,k+1):
        step=[[0,0] for _ in range(n)]
        for aidx,bidx,ar,ai in terms:
            br,bi=v[bidx]
            step[aidx][0]+=ar*br-ai*bi
            step[aidx][1]+=ai*br+ar*bi
        v=step
        factor=j*den
        accumulators=[(factor*re+v[j][0],factor*im+v[j][1])
                      for j,(re,im) in zip(detectors,accumulators)]
        bot*=factor
    pad=b*max(radii)+(b-t)*norm
    if local and pad:
        pad=min(pad,positive_walk(abs1,n,s,d)[1]-positive_walk(abs0,n,s,d)[0])
    pad+=tail
    out=[]
    for real,imag in accumulators:
        lo,hi=root(F(real*real+imag*imag,bot*bot))
        out.append((max(0,floor(SCALE*max(0,lo-pad)**2)),min(SCALE,ceil(SCALE*(hi+pad)**2))))
    return out if d is None else out[0]


def observation(bounds,e,d):
    f=lambda p,y,z: z+(1-z)*y*F(p,SCALE)
    return max(0,floor(SCALE*f(bounds[0],e[0],d[0]))),min(SCALE,ceil(SCALE*f(bounds[1],e[1],d[1])))


def masses(n,v):
    return [comb(n,j)*v**j*(SCALE-v)**(n-j) for j in range(n+1)]


def difference_upper(m,q1,q2,k):
    # Exact P[X-Y>=k] for independent binomials with probabilities q1/D,q2/D.
    x=masses(m,q1)
    upper=[0]*(m+2)
    for j in range(m,-1,-1):
        upper[j]=upper[j+1]+x[j]
    return F(sum(w*upper[min(m+1,max(0,i+k))] for i,w in enumerate(masses(m,q2))),SCALE**(2*m))


def split(iv,cells):
    lo,hi=iv
    return [(lo+(hi-lo)*i/cells,lo+(hi-lo)*(i+1)/cells) for i in range(cells)] if hi!=lo else [iv]


def check(request,result):
    if result["status"]!="PLAN":
        return None
    plan=result["design"]
    e=tuple(map(F,request["efficiency"]))
    d=tuple(map(F,request["dark"]))
    physical=[]
    rounding=0
    for row in plan["settings"]:
        vals=[]
        for j,model in enumerate(request["models"]):
            local=result["enclosure"]=="local-four-panel"
            calc=lambda w:physical_bounds(model,w,row["source"],row["detector"],local)
            w=tuple(map(F,row["window"]))
            iv=calc(w)
            if local and w[0]!=w[1]:
                intervals=[calc(wi) for wi in split(w,4)]
                iv=max(iv[0],min(x[0] for x in intervals)),min(iv[1],max(x[1] for x in intervals))
            rounding=max(rounding,*(abs(x-y) for x,y in zip(iv,row["physical"][j])))
            vals.append(iv)
        physical.append(vals)
    if rounding>1:
        raise ArithmeticError(("independent probability discrepancy in ticks",rounding))
    k,m,high=plan["threshold"],plan["shots"][0],plan["high_model"]
    errors=[F(0),F(0)]
    cells=8 if len(physical)==2 else 1
    for eta in split(e,cells):
        for dark in split(d,cells):
            for label in (0,1):
                bounds=[observation(s[label],eta,dark) for s in physical]
                if len(bounds)==1:
                    v=bounds[0][0 if label==high else 1]
                    w=masses(m,v)
                    prob=F(sum(w[:k]) if label==high else sum(w[k:]),SCALE**m)
                elif label==high:
                    prob=difference_upper(m,bounds[1][1],bounds[0][0],1-k)
                else:
                    prob=difference_upper(m,bounds[0][1],bounds[1][0],k)
                errors[label]=max(errors[label],prob)
    return {"max_probability_rounding_ticks":rounding,
            "independent_error_upper_ticks":[ceil(v*10**12) for v in errors],
            "meets_target":max(errors)<=F(request["alpha"])}
