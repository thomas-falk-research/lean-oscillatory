"""Scratch check of the drafted RES-G / RES-B / RES-D formulas (exact rationals; true solution by Taylor with a
rigorous tail). Not the registered test. Seeds fixed."""
from fractions import Fraction as Q
from math import comb, factorial, isqrt
from random import Random
import sys

class C:  # Gaussian rational
    __slots__=("re","im")
    def __init__(s,re=0,im=0): s.re=Q(re); s.im=Q(im)
    def __add__(s,o): return C(s.re+o.re,s.im+o.im)
    def __sub__(s,o): return C(s.re-o.re,s.im-o.im)
    def __mul__(s,o):
        if not isinstance(o,C): o=C(o)
        return C(s.re*o.re-s.im*o.im, s.re*o.im+s.im*o.re)
    def conj(s): return C(s.re,-s.im)
    def n2(s): return s.re*s.re+s.im*s.im
I=C(0,1)
def vadd(a,b):
    r=dict(a)
    for k,x in b.items(): r[k]=r.get(k,C())+x
    return r
def vscale(a,c): return {k:x*c for k,x in a.items()}
def H(S,g):
    r={}
    for z,hz in S.items():
        for y,gy in g.items():
            x=y+z; r[x]=r.get(x,C())+hz*gy
    return r
def ip(a,b):
    s=C()
    for k,x in a.items():
        if k in b: s=s+x.conj()*b[k]
    return s
def n2(a): return sum((x.n2() for x in a.values()),Q(0))
def up_sqrt(x,dig=30):
    k=isqrt(int(x*10**(2*dig))); 
    while Q(k*k,10**(2*dig))<x: k+=1
    return Q(k,10**dig)
def lo_sqrt(x,dig=30):
    k=isqrt(int(x*10**(2*dig))); return Q(k,10**dig)

def run(seed):
    rng=Random(seed)
    rq=lambda: Q(rng.randrange(-5,6),rng.randrange(1,5))
    S={0:C(rq())}
    a,b=C(rq(),rq()),C(rq(),rq())
    S[1]=a; S[-1]=a.conj(); S[2]=b; S[-2]=b.conj()
    M=sum(up_sqrt(h.n2()) for h in S.values())
    t=Q(rng.randrange(-4,5),rng.randrange(2,5))
    f={x:C(rq(),rq()) for x in range(-1,2)}
    N=rng.randrange(0,5)
    # candidate: Taylor coefficients perturbed
    v=[]; g=dict(f)
    for j in range(N+1):
        vj=vscale(g, C(Q(1,factorial(j))))
        if rng.random()<0.7: vj=vadd(vj,{rng.randrange(-2,3):C(rq()*Q(1,50),rq()*Q(1,50))})
        v.append(vj); g=vscale(H(S,g), I*C(t))
    Mw=rng.randrange(0,4)
    w=[{x:C(rq(),rq()) for x in range(-1,3)} for _ in range(Mw+1)]
    def res(v,Nn):
        out=[]
        for j in range(Nn+1):
            a=vscale(v[j+1],C(j+1)) if j<Nn else {}
            out.append(vadd(a, vscale(H(S,v[j]), I*C(-t))))
        return out
    r=res(v,N); rho=res(w,Mw)
    E=sum((ip(r[j],r[k]).re/Q(j+k+1) for j in range(N+1) for k in range(N+1)),Q(0))
    D=sum((ip(rho[j],rho[k]).re/Q(j+k+1) for j in range(Mw+1) for k in range(Mw+1)),Q(0))
    imE=sum((ip(r[j],r[k]).im/Q(j+k+1) for j in range(N+1) for k in range(N+1)),Q(0))
    assert imE==0 and E>=0 and D>=0
    def Es(s_): return sum((ip(r[j],r[k]).re*s_**(j+k+1)/Q(j+k+1) for j in range(N+1) for k in range(N+1)),Q(0))
    F=sum((ip(r[j],r[k]).re/Q((j+k+1)*(j+k+3)) for j in range(N+1) for k in range(N+1)),Q(0))
    assert F>=0 and F<=E/2
    P=[sum((ip(r[j],r[i-j]).re for j in range(max(0,i-N),min(N,i)+1)),Q(0)) for i in range(2*N+1)]
    Qd=[sum((ip(rho[j],rho[i-j]).re for j in range(max(0,i-Mw),min(Mw,i)+1)),Q(0)) for i in range(2*Mw+1)]
    J=sum((P[i]*Qd[j]/Q((i+1)*(i+j+2)) for i in range(len(P)) for j in range(len(Qd))),Q(0))
    Jrev=sum((Qd[i]*P[j]/Q((i+1)*(i+j+2)) for i in range(len(Qd)) for j in range(len(P))),Q(0))
    assert 0<=J<=E*D and J+Jrev==E*D
    assert F==sum((P[i]/Q((i+1)*(i+3)) for i in range(len(P))),Q(0))
    global CNT
    CNT['J<2DF']+= (J/2<D*F); CNT['J>2DF']+= (J/2>D*F)
    # true solution at s*t, Taylor to K with tail
    def true(time,K=None):
        u={}; g=dict(f); k=0; x=abs(time)*M
        while True:
            u=vadd(u,g); k+=1
            g=vscale(H(S,g), I*C(time)*C(Q(1,k)))
            tail=x**k/factorial(k)
            if k>8 and x<k and tail*up_sqrt(n2(f))/(1-x/(k+1)) < Q(1,10**18): return vadd(u,{}),tail*up_sqrt(n2(f))/(1-x/(k+1)),g
    e0=up_sqrt(n2(vadd(f,vscale(v[0],C(-1)))))
    e0lo=lo_sqrt(n2(vadd(f,vscale(v[0],C(-1)))))
    worst=[]
    for s in (Q(0),Q(1,3),Q(1,2),Q(1)):
        u,tail,_=true(s*t)
        V={}
        for j in range(N+1): V=vadd(V,vscale(v[j],C(s**j)))
        err_lo=lo_sqrt(n2(vadd(u,vscale(V,C(-1)))))-tail
        assert 0<=Es(s)<=E
        bound=e0+up_sqrt(s*Es(s))
        global GAIN
        if s*E>0: GAIN=min(GAIN,float(Es(s)/E))
        assert err_lo<=bound,("RES-G",seed,s,float(err_lo),float(bound))
        worst.append(float(err_lo/bound) if bound>0 else 0.0)
    # RES-B at s=1
    bsum=Q(0)
    for i in range(N+1):
        bi={}
        for k in range(i+1): bi=vadd(bi,vscale(r[k],C(Q(comb(i,k),comb(N,k)))))
        bsum+=up_sqrt(n2(bi))
    boundB=e0+bsum/(N+1)
    assert err_lo<=boundB,("RES-B",seed,float(err_lo),float(boundB))
    # RES-D
    gfun={}
    for wj in w: gfun=vadd(gfun,wj)
    Vend={}
    for vj in v: Vend=vadd(Vend,vj)
    pair=C()
    for j in range(Mw+1):
        for k in range(N+1): pair=pair+ip(w[j],r[k])*C(Q(1,j+k+1))
    center=ip(gfun,Vend)+ip(w[0],vadd(f,vscale(v[0],C(-1))))-pair
    val=ip(gfun,u)
    gap_lo=lo_sqrt((val-center).n2())-tail*up_sqrt(n2(gfun))
    boundDF=up_sqrt(D)*(e0+up_sqrt(F))
    boundJ=up_sqrt(D)*e0+up_sqrt(J/2)
    boundRev=up_sqrt(D)*e0+up_sqrt(Jrev/2)
    CNT['rev-violated']+= (lo_sqrt((val-center).n2())-tail*up_sqrt(n2(gfun)) > boundRev)
    assert gap_lo<=boundJ,('RES-D-J',seed,float(gap_lo),float(boundJ))
    boundD=min(boundDF,boundJ)
    assert gap_lo<=boundD,("RES-D",seed,float(gap_lo),float(boundD))
    # plants: wrong sign of the pairing, missing e0 term, bilinear pairing: count how often they would violate
    viol={}
    for name,c2 in (("pair+",ip(gfun,Vend)+ip(w[0],vadd(f,vscale(v[0],C(-1))))+pair),
                    ("no-e0",ip(gfun,Vend)-pair),
                    ("uncorrected",ip(gfun,Vend))):
        viol[name]= lo_sqrt((val-c2).n2())-tail*up_sqrt(n2(gfun)) > boundD
    return max(worst), float(err_lo/boundB) if boundB>0 else 0.0, float(gap_lo/boundD) if boundD>0 else 0.0, viol

GAIN=1.0
CNT={'J<2DF':0,'J>2DF':0,'rev-violated':0}
n=int(sys.argv[1]); tot={"pair+":0,"no-e0":0,"uncorrected":0}; mg=mb=md=0.0
for seed in range(n):
    a,b,d,viol=run(seed); mg=max(mg,a); mb=max(mb,b); md=max(md,d)
    for k in viol: tot[k]+=viol[k]
print('cross-energy:',CNT)
print(f"causal forms, {n} seeds (smallest E(s)/E seen {GAIN:.4g}): all three bounds hold; max err/bound RES-G {mg:.4f}, RES-B {mb:.4f}, RES-D {md:.4f}; plants violating the RES-D bound: {tot}")
