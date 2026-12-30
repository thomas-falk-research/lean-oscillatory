# SPDX-License-Identifier: Apache-2.0
"""Provable worst off-grid loss in the limiting spectral model."""
from flint import arb as R, acb as C, ctx
from phase import loss
from tail import normalizer
from targets import require
from functools import lru_cache

def span(q,base=2,places=21):
    require(1<=q<=256 and base in [2,3],"grid parameters")
    d,b=normalizer()
    a=-d*b
    p=R.pi()
    h=R(1)/q
    eps=R(10)**(-places)
    require(2*a+5*p/4<6,"curvature")
    def D(x):
        if base==2: return x.sin_pi()*C(-x/2).exp_pi_i()/p
        return (C(x/2).exp_pi_i()-C(-3*x/2).exp_pi_i())/C(0,2*p)
    @lru_cache(maxsize=1024)
    def grid(j):
        return D(h*j)
    def evaluate(j,u):
        w=D((j+u)*h)-(1-u)*grid(j)-u*grid(j+1)
        return a*u*(1-u)*h*h+abs(w),w

    cur=[(j,R(0),R(1),R(0),R(0)) for j in range(q)]
    best=R(0)
    arg=None
    nodes=0
    while cur:
        require(nodes<200000,"subdivision")
        new=[]
        for j,l,r,m,n in cur:
            upper=m.max(n)+6*((r-l)*h)**2/8
            if upper<best+eps: continue
            left=l
            vl=m
            for k in range(1,base):
                u=l+(r-l)*k/base
                vu,w=evaluate(j,u)
                nodes+=1
                if vu>best:
                    best=vu.lower()
                    arg=j,u
                new.append((j,left,u,vl,vu))
                left,vl=u,vu
            new.append((j,left,r,vl,n))
        cur=new
    # Construct phases aligning the complex error and tying the sampled endpoints.
    j,u=arg
    gap,w=evaluate(j,u)
    mult=w.conjugate()/abs(w)
    def f(x): return (mult*D(x)).real
    v=h*(j+R(".5"))+(f(h*j)-f(h*(j+1)))/(2*a*h)
    def value(x): return f(x)-a*(x-v)*(x-v)
    z0=value(h*j)
    z1=value(h*(j+1))
    require(z0.overlaps(z1),"tied vertices")
    require(-2<v<3 and -4*a+1/p<z0,"exterior")
    for k in range(-4*q,5*q+1):
        if k not in [j,j+1]:
            require(value(k*h)<z0,("competitor",q,k))
    chord=value((j+u)*h)-z0.max(z1)
    require(gap.overlaps(chord) and chord>best-eps,"witness")
    answer=R(best,eps)
    if q%2: require(answer.overlaps(loss(a,q)),"odd formula")
    else: require(answer<loss(a,q),"even upper bound")
    return answer,(v,mult),nodes

if __name__=="__main__":
    with ctx.workprec(180):
        for q in (1,2,3,4,5,6,7,8,9,10,12,16,24,32,48,64):
            x,_,n=span(q)
            y,_,m=span(q,3)
            require(x.overlaps(y),"pruning mismatch")
            print(q,x.str(18),n,m)

