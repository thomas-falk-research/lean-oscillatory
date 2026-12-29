# SPDX-License-Identifier: Apache-2.0
"""Two local checks, using direct moments and Gauss quadrature with log derivatives."""
from flint import arb as R, acb as C, ctx
from centers import direct
from targets import cases,require
from tail import normalizer

def quadrature(t,x,orders):
    n=448
    k=R.pi()
    y=3*k/8
    # ellipse parameter 2 on [0,1], absolute argument <=9/8.
    bound=8*(67*y.sinh()+64*y).exp()/2**(2*n)*((k*9/8).max(y.cosh()))**2
    require(bound<R("1e-95"),"quadrature")
    rad=R(0,bound)
    i=C(0,1)
    v=[C(0)]*len(orders)
    for j in range(n):
        node,w=R.legendre_p_root(n,j,weight=True)
        a=k*(node+1)/2
        y=a.cos()
        z=(i*t*y).exp()*w/2
        for m,(p,q) in enumerate(orders):
            v[m]+=z*(i*y)**p*a**q*(a*x+q*k/2).cos()
    return [z+C(rad,rad) for z in v]

def state(t,x,b,rad,integrals,logform):
    orders=[(0,0),(1,0),(0,1),(2,0),(1,1),(0,2)]
    def enlarge(z,q):
        k=R.pi()
        w=R(0,rad*(k**q/(q+1)+k**(q+1)/(q+2)))
        return z+C(w,w)
    f,u,v,uu,uv,vv=[enlarge(z,q) for z,(_,q) in zip(integrals,orders)]
    t=t+R(0,rad)
    r=t.root(3)
    a=abs(f)
    require(a>0,"zero")
    s=t*a-b*r*r
    if logform:
        m=(u/f).real
        n=(v/f).real
        g=a*(1+t*m)-2*b/(3*r)
        h=a*t*n
        p=a*(2*m+t*((uu/f-(u/f)**2).real+m*m))+2*b/(9*t*r)
        q=a*(n+t*((uv/f-u*v/(f*f)).real+m*n))
        z=a*t*((vv/f-(v/f)**2).real+n*n)
    else:
        def dot(y,w): return y.real*w.real+y.imag*w.imag
        a1=dot(u,f)/a
        a2=dot(v,f)/a
        g=a+t*a1-2*b/(3*r)
        h=t*a2
        p=2*a1+t*(dot(uu,f)+dot(u,u)-a1*a1)/a+2*b/(9*t*r)
        q=a2+t*(dot(uv,f)+dot(u,v)-a1*a2)/a
        z=t*(dot(vv,f)+dot(v,v)-a2*a2)/a
    return s,g,h,p,q,z

def verify(c,b):
    t,x=R(c.t),R(c.x)
    require(0<t<67 and 0<=x<64,"range")
    orders=[(0,0),(1,0),(0,1),(2,0),(1,1),(0,2)]
    a0=direct(t,x,orders)
    a1=quadrature(t,x,orders)
    require(all(v.overlaps(w) and abs(v-w)<R("1e-60") for v,w in zip(a0,a1)),"independent moments")
    for route,vals in enumerate((a0,a1)):
        s,g,h,*_=state(t,x,b,0,vals,route)
        mu=R(".5")
        eps=R("1e-47")
        require(abs(g)+abs(h)<eps,"gradient")
        _,_,_,p,q,z=state(t,x,b,R(".0001"),vals,route)
        require(p < -mu and z < -mu and (p+mu)*(z+mu)>q*q,"negative definite")
        require(s>R(c.low)>R(c.barrier) and s+eps**2/(2*mu)<R(c.low)+R("1e-44"),"objective")
        print(c.name,route,s.str(48),"Hessian",p.str(5),q.str(5),z.str(5))

if __name__=="__main__":
    with ctx.workprec(270):
        for case in cases: verify(case,normalizer()[1])
        print("Local checks passed")

