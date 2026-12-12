# SPDX-License-Identifier: Apache-2.0
"""Independent integral route, and previous pointwise evaluation paths."""
from functools import lru_cache
from flint import acb as C, arb as R, ctx
from reference import legacy
from fast import Model,score
from targets import require

I=C(0,1)

class Pointwise(Model):
    """Previous 192-bit point evaluator with the same search and response format."""
    def __init__(self,time,tol):
        super().__init__(time,tol)
        self.n=legacy.airy_order(self.r)
        self.j=0

    def evaluate(self,s):
        t,r=self.t,self.r
        x=self.v+s
        j=(legacy.airy_bessel(r,(x-t)/r,self.n) if self.n else legacy.contour(t,x,r))
        h,k=legacy.endpoint(t,x)
        self.j=max(self.j,k)
        full=C(x/2).exp_pi_i()*j+x.sin_pi()/R.pi()*h
        return abs(full)*t-self.offset

class Reduced(Pointwise):
    """Make the prior method competitive by targeting the requested precision."""
    def __init__(self,time,tol):
        super().__init__(time,tol)
        self.n=0
        for n in range(1,13):
            if 50*self.r*self.r*(32/(self.r*self.r))**n < self.tol/32:
                self.n=n
                break

    def evaluate(self,s):
        t,r=self.t,self.r
        x=self.v+s
        j=(legacy.airy_bessel(r,(x-t)/r,self.n) if self.n else legacy.contour(t,x,r))
        term=w=C(t/x)
        for k in range(1,16):
            term=term*(-I*t)*(2*k-1)/(x*x-k*k)
            if abs(term)<self.tol/32:
                self.j=max(self.j,k)
                rad=R(0,abs(term))
                w+=C(rad,rad)
                break
            w+=term
        else: raise ArithmeticError("endpoint error")
        return abs(t*j+C(-x/2).exp_pi_i()*(-I*t).exp()*x.sin_pi()/R.pi()*w)-self.offset

def flush():
    legacy.coefficient.cache_clear()
    legacy.check_airy.cache_clear()
    legacy.nodes.cache_clear()
    gauss.cache_clear()

@lru_cache(maxsize=8)
def gauss(n,bits):
    return [R.legendre_p_root(n,j,weight=True) for j in range(n)]

class Alternate(Model):
    """Slope 1/2 for J. Fixed real Laplace panel for H, all moments bypassed."""
    def __init__(self,time,tol):
        super().__init__(time,tol)
        t,r=self.t,self.r
        self.n,self.j=112,80
        lam=1+I/2
        w=9*abs(lam)
        bound=R(11)/48*54+R(729)/24+w+w**5/(120*256)/(1-w**2/(42*256))
        require(bound<58,"alternate ellipse")
        self.ray=[]
        for a,b in gauss(self.n,ctx.prec):
            z=4*(1+a)*lam/r
            self.ray.append((I*z,4*b*lam*(I*(z*self.v-t*z.sin())).exp()/(R.pi()*r)))
        self.ray_error=10*8*R(58).exp()/2**(2*self.n)+2*R(-98).exp()
        self.laplace=[(50*(1+a),50*b*(-50*(1+a)).exp()) for a,b in gauss(self.j,ctx.prec)]
        self.lap_error=800*R(16).exp()/2**(2*self.j)+R(-100).exp()

    def evaluate(self,s):
        t,x=self.t,self.v+s
        j=sum(((w*s).exp()*v).real for w,v in self.ray)+R(0,self.ray_error)
        require(t*(R("112.5")/x)**2*(R("112.5")/x).cosh()/2 < R("3.5"),"Laplace bound")
        h=sum(w*(-I*t*(y/x).cosh()).exp() for y,w in self.laplace)
        e=R(0,self.lap_error)
        value=(I*R.pi()*x/2).exp()*j+(h+C(e,e))*(R.pi()*x).sin()/(R.pi()*x)
        return t*abs(value)-self.offset

def trisection(m):
    # A separate traversal and looser curvature bound. Enumerate trisections in layers.
    spans=[(R(-2),R(2),score(m,R(-2)),score(m,R(2)))]
    best=spans[0][2].lower().max(spans[0][3].lower())
    while spans:
        nxt=[]
        for l,h,a,b in spans:
            if a.max(b)+R("1.25")*(h-l)*(h-l)<best+m.tol:continue
            u=(2*l+h)/3
            v=(l+2*h)/3
            x,y=score(m,u),score(m,v)
            best=best.max(x.lower()).max(y.lower())
            nxt.extend([(l,u,a,x),(u,v,x,y),(v,h,y,b)])
            require(m.calls<100000,"work cap")
        spans=nxt
    return best.union(best+m.tol)

