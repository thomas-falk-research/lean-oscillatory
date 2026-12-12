# SPDX-License-Identifier: Apache-2.0
"""Independent images, hostile inputs, spectral witnesses, and high-time validation."""
from random import Random
from fractions import Fraction as Q
from flint import arb as R, acb as C, ctx
from miller import row,pair,verify,ERR,S
from centers import direct
from targets import require,cases
from tail import normalizer,real
from record import literal,midpoint,finite
from fast import precision,Packet,maximize,sample_grid,score,I
from rivals import gauss,Alternate,trisection
from phase import extremum
from sampling import span

def separate_j(t,x):
    r=t.root(3)
    lam=1+I/2
    raw=C(0)
    for a,b in gauss(112,ctx.prec):
        z=4*(1+a)*lam/r
        raw+=4*b*lam*(I*(x*z-t*z.sin())).exp()
    require(abs((x-t)/r)<R("2.001"),"outer order")
    return raw.real/(r*R.pi())+R(0,R("1e-39"))

def geometric(time,M,freq):
    """Sum both families of Laplace integrals before integrating numerically."""
    t,x=real(time),real(abs(freq))
    m=R(M)
    p=R.pi()
    y=m-x
    z=(I*p*x/2).exp()*separate_j(t,x)
    if y<5*t/4:
        z+=(-1)**(M+1)*(I*p*y/2).exp()*separate_j(t,y)
    low=x.min(y)
    def f(u,_):
        s=u/low
        return (-I*t*s.cosh()).exp()*((-x*s).exp()+(-y*s).exp())/(1+(-m*s).exp())
    endpoint=C.integral(f,0,66)/low
    e=R(0,2*R(-66).exp()/low+R(-400).exp())
    return z+(p*x).sin()*endpoint/p+C(e,e)

def reject(fn):
    try:fn()
    except (ValueError,ArithmeticError):return
    raise AssertionError("bad input survived")

def hostile():
    a=list(row(125,1))
    for k in (0,1,100,236):
        bad=a.copy()
        bad[k]+=10**14
        reject(lambda:verify(bad,125,1))
    reject(lambda:verify([-w for w in a],125,1))
    reject(lambda:verify(a[:80]+[0]*(len(a)-80),125,1))
    for args in [(4095,8167,4083),(4096,9000,4096),(4096,12288,4000),(4096,8192.0,4096)]:
        reject(lambda:finite(*args))
    for t,eps in [(4095,Q("1e-8")),(10**18+1,Q("1e-8")),(4096,Q("1e-12")),(4096.,Q(".01"))]:
        reject(lambda:Packet(t,eps))
    # Verify a planted wrong sign and the omission of the fractional endpoint are detectable.
    z=literal(4096,8167,Q("4083.5"))
    single=(I*R.pi()*R("4083.5")/2).exp()*separate_j(R(4096),R("4083.5"))
    require(abs(z)>R(".08") and abs(z-2*single)>R(".0001"),"endpoint plant")
    require(abs(z-(single-single))>R(".08"),"parity plant")
    print("Mutated recurrence, sign, truncation, fractional term and out-of-domain tests passed")

def independent_points():
    rng=Random(14912)
    tests=[(0,1,2),(0,0,1),(125,125,1),(250,249,2),(125,135,1),(2,9,7)]
    tests+=[(rng.randrange(125*64),rng.randrange(135*64),64) for _ in range(28)]
    for j,k,d in tests:
        a,b=pair(j,k,d)
        v=direct(R(j)/d,R(k)/d,[(0,0)])[0]
        require(abs(C(a,b)/(S*S)-v)<real(ERR),"Miller v integral")
    print(len(tests),"independent compact checks")

def records():
    tests=[(4096,8166,4083),(4096,8167,Q("4083.5")),(4096,8166,Q("4082.95")),
           (4096,8166,4082),(4096,12288,Q("4083.5")),(4096,12288,Q("4083.000000000001")),
           (4096,8192,4064),(4096,8192,4128),(Q("5000.5"),9999,Q("5000.25"))]
    for t,m,x in tests:
        z,_,_=finite(t,m,-x)
        g=geometric(t,m,x)
        v=midpoint(t,m,x)
        w=literal(t,m,x)
        require(all(y.is_finite() and y.overlaps(z) and y.overlaps(w)
                    and y.rad()*real(t)<R("1e-11") for y in [z,v,g,w]),"record")
        print("sampled",t,m,x,"|response|",abs(z).str(15))
    for r in [100,1000,1000000]:
        t=r**3
        for m,x in [(3*t,Q(t)+Q(1,2)),(2*t-1,Q(t)-Q(1,2)),(2*t,Q(t)+Q(1,3))]:
            y=geometric(t,m,x)
            z=finite(t,m,x)[0]
            require(y.overlaps(z) and abs(y-z)*t<R("1e-11"),"geometric")
        u=real(Q(t)+Q(1,2))
        v=(I*R.pi()*u/2).exp()*separate_j(R(t),u)
        z=geometric(t,3*t,Q(t)+Q(1,2))
        gain=(z-v)*t*(I*t).exp()*R.pi()/u.sin_pi()
        ideal=(R.pi()/3)/(R.pi()/3).sin()
        require(abs(gain-ideal)<R(4)/t,"finite-record gain")
        print("gain",t,gain.str(9))

def high():
    rng=Random(144778)
    counts=0
    for t in (4096,Q("4096.125"),10**5,10**6,10**9,10**12,10**18):
        for tol in (Q("1e-8"),Q("1e-11")):
            new=Packet(t,tol)
            other=Alternate(t,tol)
            for s in [R(-2),R(2),R(0)]+[R(rng.randrange(-2000,2000))/1000 for _ in range(7)]:
                require(score(new,s).overlaps(score(other,s)),"model")
                counts+=1
            q=4
            w,x=maximize(new)
            p=trisection(other)
            u,k,_=sample_grid(new,q)
            # Enumerate independently around floor(t + d*r), with extra guard bins.
            n=int(other.v.floor().unique_fmpz())
            v=[]
            for j in range((n-3)*q,(n+4)*q+1):
                f=R(j)/q-other.v
                if abs(f)<R("2.005"):
                    v.append(score(other,f))
            low=max(v,key=lambda z:float(z.mid()))
            require(w.overlaps(p) and u.overlaps(low) and score(other,x-other.v)>p.lower()-2*real(tol),"maxima")
            print("continuum",t,tol,w.str(13),"q4",u.str(13),"counts",new.calls,other.calls)
    print(counts,"high-time comparisons")

def phases():
    # Build rational times with prescribed limiting phase and crest position modulo four.
    d,b=normalizer()
    a=-d*b
    c=2*a/15
    contact,m=extremum(a)
    for name,q,v,mult,target in ([("minimum",1,R(".5"),(-I*3*R.pi()/4).exp(),c+m),
                                  ("maximum",1,R(".5"),(I*R.pi()/4).exp(),c+1/R.pi())]+
                                  [("loss",q,*span(q)[1],span(q)[0]) for q in (1,2,3,4,8)]):
        # t=2*pi*j-arg(mult) and v=t+d*r. Select within a fixed 6000-point block.
        first=10**17
        arg=mult.arg()
        best=R(10)
        for k in range(first,first+6000):
            t=2*R.pi()*k-arg
            delta=t+d*t.root(3)-v
            dist=abs(delta-4*((delta+2)/4).floor())
            if dist<best: best,t0=dist,t
        # Refine the return using integer steps near convergents of the local rotation.
        for step in (226,364913,1990414,87213303,788900555):
            def distance(y):
                g=y+d*y.root(3)-v
                return g-4*((g+2)/4).floor()
            dx=2*R.pi()*step
            a0=distance(t0)
            a1=distance(t0+dx)
            k=int((-a0/(a1-a0)+R(".5")).floor().unique_fmpz())
            if abs(distance(t0+dx*k))<best:
                t0+=dx*k
                best=abs(distance(t0))
        t=Q(int((t0*10**19).floor().unique_fmpz()),10**19)
        p=Packet(t,Q("1e-9"))
        val=maximize(p)[0]
        grid=sample_grid(p,q)[0]
        measured=val-grid if name=="loss" else val
        verify=Alternate(t,Q("1e-9"))
        check=trisection(verify)
        bins=sample_grid(verify,q)[0]
        require(check.overlaps(val) and grid.overlaps(bins),"witness crossover")
        print("phase",name,q,t,measured.str(10),"vs",target.str(12),"misalignment",best.str(4))
        require(abs(measured-target)<R("2e-6"),"selected witness")

if __name__=="__main__":
    with precision():
        hostile()
        independent_points()
        records()
        high()
        phases()
        print("Audit passed")

