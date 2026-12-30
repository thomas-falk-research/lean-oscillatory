# SPDX-License-Identifier: Apache-2.0
"""Global maxima of one centered FM period for 4096 <= t <= 10^18."""
from contextlib import contextmanager
from fractions import Fraction as Q
from functools import lru_cache
from math import factorial
from flint import acb as C, arb as R, arb_poly, acb_poly, acb_series, ctx
from targets import require
from tail import normalizer,real

BITS=192
I=C(0,1)

@lru_cache(maxsize=2)
def constants(prec):
    require(prec==ctx.prec and prec>=180,"precision")
    d,b=normalizer()
    # Coarse rational invariants for the order expansion.
    a=1/R(3).sqrt()
    L=2*a
    v=R(8)/3
    beta=4*a/9*(1-v/(20*(1-v/42)))
    require(beta>R(".215"),"complex perturbation")
    tilt=R(".81")*a+R("2.01")*L/6
    require(tilt<1 and 8*L/R.pi()*2*R(2).exp()<50,"Cauchy circle")
    require(8*tilt-512*beta < -100 and tilt-192*beta < -40,"Cauchy exterior")
    require(L**3/R.pi()*2/(3*R(".12"))<3 and 5*R.pi()/4*R("1.01")+R(".001")<4,"curvature")
    return d,b

@lru_cache(maxsize=2048)
def coef(k,l):
    if k==0: return Q(int(l==0))
    if l<1 or l>k: return Q(0)
    return -sum(Q(j,k*factorial(2*j+3))*coef(k-j,l-1) for j in range(1,k+1))

@lru_cache(maxsize=4)
def derivatives(prec):
    d,b=constants(prec)
    w=[b,R(0)]
    for i in range(150):
        w.append(2*d*w[i]+2*i*w[max(0,i-1)])
    return w

@lru_cache(maxsize=2048)
def scaled_coeff(k,m,prec):
    w=derivatives(prec)
    return sum(real(coef(k,l))*w[2*k+3*l+m] for l in range(k+1))/factorial(m)

@contextmanager
def precision():
    cap=ctx.cap
    try:
        with ctx.workprec(BITS):
            ctx.cap=16
            yield
    finally:
        ctx.cap=cap

def clear():
    for obj in [constants,derivatives,scaled_coeff,coef]:
        obj.cache_clear()

def polynomials(t,v,r,goal):
    q=6/r
    for n in range(4,61):
        bound=50*r*r*q**n+3*t*R(-100).exp()
        if bound<goal/50:break
    else: raise ArithmeticError("increase expansion order")
    powers=[r*r,r,R(1)]
    for j in range(3,n):powers.append(powers[-1]/r)
    p=arb_poly([sum(powers[2*k+m]*scaled_coeff(k,m,ctx.prec)
                    for k in range((n-1-m)//2+1)) for m in range(n)])
    # Laplace transform truncated at J moments, then Taylor shifted by s.
    low=v-R("2.01")
    for j in range(1,14):
        q0=(R("2.01")/v)**j*t/low
        q1=t/low
        for l in range(1,j+1):
            q1*=t*(2*l-1)/(low*low-l*l)
        if q0+q1<goal/50:break
    else: raise ArithmeticError("endpoint truncation")
    # Expand the finite beta-moment expression as a polynomial in s.
    require(ctx.cap>=j,"set series cap")
    nu=acb_series([v,1],prec=j)
    term=total=t/nu
    for l in range(1,j):
        term=term*(-I*t)*(2*l-1)/(nu*nu-l*l)
        total+=term
    z=acb_poly(list(total))*((-I*t).exp()/R.pi())
    err=bound+q0+q1
    return p,z,err,n,j

class Model:
    def __init__(self,time,tol):
        require(isinstance(time,(Q,int)) and 4096<=time<=10**18,"time outside [4096,10^18]")
        require(isinstance(tol,(Q,int)) and Q(1,10**11)<=tol<=Q(1,100),"tolerance")
        self.t=real(time)
        self.r=self.t.root(3)
        d,b=constants(ctx.prec)
        self.v=self.t+d*self.r
        self.offset=b*self.r*self.r
        self.tol=real(tol)
        self.calls=0

class Packet(Model):
    def __init__(self,t,tol):
        super().__init__(t,tol)
        self.p,self.z,self.error,self.n,self.j=polynomials(self.t,self.v,self.r,self.tol)

    def evaluate(self,s):
        x=self.v+s
        h=C(-x/2).exp_pi_i()
        z=self.p(s)+h*x.sin_pi()*self.z(s)
        return abs(z)-self.offset+R(0,self.error)

def score(m,s):
    require(abs(s)<R("2.01"),"outside certified band")
    m.calls+=1
    z=m.evaluate(s)
    require(z.is_finite() and z.rad()<m.tol/8,"point enclosure")
    return z

def maximize(m):
    # Bound modulus of demodulated complex amplitude using the chord.
    L,H=R(-2),R(2)
    a=score(m,L)
    b=score(m,H)
    best=a.lower()
    arg=L
    if b.lower()>best: best,arg=b.lower(),H
    work=[(L,H,a,b)]
    upper=best
    while work:
        l,h,x,y=work.pop()
        gap=h-l
        bound=x.max(y)+gap*gap
        if bound<best+m.tol:
            upper=upper.max(bound.upper())
            continue
        require(m.calls<100000,"work cap")
        s=(l+h)/2
        f=score(m,s)
        if f.lower()>best: best,arg=f.lower(),s
        work.append((l,s,x,f))
        work.append((s,h,f,y))
    require(best<=upper and upper-best<m.tol,"width")
    return best.union(upper),m.v+arg

def sample_grid(m,q):
    require(isinstance(q,int) and 1<=q<=256,"integer q from 1 through 256")
    mid=int((m.v*q).mid().floor().unique_fmpz())
    require(abs(m.v*q-mid)<R("1.1"),"grid center")
    best=None
    arg=None
    possible=[]
    for k in range(mid-2*q-2,mid+2*q+3):
        s=R(k)/q-m.v
        if abs(s)>2:continue
        z=score(m,s)
        possible.append((k,z))
        if best is None or z.lower()>best.lower():arg=k
        best=z if best is None else best.max(z)
    possible=[k for k,z in possible if not z<best.lower()]
    return best,arg,possible

def solve(t,q,tol,engine=Packet):
    with precision():
        model=engine(t,tol)
        answer,x=maximize(model)
        chosen,k,options=sample_grid(model,q)
        return {"t":str(t),"q":q,"scaled_tol":str(tol),"scaled_peak":answer.str(18),
                "peak_amplitude":((answer+model.offset)/model.t).str(28),
                "near_optimal_positive_x":x.str(32),
                "grid_witness":str(Q(k,q)),"possible_grid_indices":options,
                "scaled_grid":chosen.str(18),"scaled_miss":(answer-chosen).str(18),
                "amplitude_miss":((answer-chosen)/model.t).str(18),
                "evaluations":model.calls,"orders":[model.n,model.j]}

if __name__=="__main__":
    import argparse,json
    CLI=argparse.ArgumentParser(description=__doc__)
    CLI.add_argument("time",type=Q)
    CLI.add_argument("--q",type=int,default=1)
    CLI.add_argument("--tol",type=Q,default=Q(1,10**8))
    args=CLI.parse_args()
    try: print(json.dumps(solve(args.time,args.q,args.tol),indent=2))
    except (ValueError,ArithmeticError) as e: CLI.error(str(e))
