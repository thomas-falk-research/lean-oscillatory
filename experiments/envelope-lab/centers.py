# SPDX-License-Identifier: Apache-2.0
"""Explore the three candidate critical points using unsplit integral derivatives."""
from flint import arb as R, acb as C, ctx

def direct(t,x,orders):
    i=C(0,1)
    def moment(p,q):
        def f(k,flag):
            c=k.cos()
            return (i*(t*c+x*k)).exp()*(i*c)**p*(i*k)**q
        return C.integral(f,-R.pi(),R.pi())/(2*R.pi())
    return [moment(*pq) for pq in orders]

def state(t,x,b):
    f,u,v,uu,uv,vv=direct(t,x,[(0,0),(1,0),(0,1),(2,0),(1,1),(0,2)])
    a=abs(f)
    dt=(u/f).real
    dx=(v/f).real
    r=t.root(3)
    score=t*a-b*r*r
    g=a*(1+t*dt)-2*b/(3*r)
    h=a*t*dx
    p=a*(2*dt+t*((uu/f-(u/f)**2).real+dt*dt))+2*b/(9*t*r)
    q=a*(dx+t*((uv/f-u*v/(f*f)).real+dt*dx))
    s=a*t*((vv/f-(v/f)**2).real+dx*dx)
    return score,g,h,p,q,s

def airy():
    k=R(2).root(3)
    d=-R(".809")
    for _ in range(6):
        d=(d-(k*d).airy_ai(1)/(k*k*d*(k*d).airy_ai())).mid()
    return d,k*(k*d).airy_ai()

if __name__=="__main__":
    ctx.prec=226
    d,b=airy()
    print("AIRY",d,b)
    for T,X in [("7.06292","5.469737"),("66.784193746","63.4923481"),(".87482","0")]:
        t,x=R(T),R(X)
        for j in range(4):
            score,g,h,p,q,s=state(t,x,b)
            print("jet",j,*(w.str(6) for w in [g,h,p,q,s]))
            if j<3:
                t,x=(t-(s*g-q*h)/(p*s-q*q)).mid(),(x-(p*h-q*g)/(p*s-q*q)).mid()
                if X=="0": x=R(0)
        print(t,x,score,sep="\n")

