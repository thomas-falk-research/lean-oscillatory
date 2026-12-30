# SPDX-License-Identifier: Apache-2.0
"""Two analytic reductions and arithmetic checks for the limiting minimax."""
from flint import arb as R, ctx
from tail import normalizer
from targets import require

def extremum(a):
    w=R.pi()/2
    def f(z): return -a*z*z-((3*w*z).cos()+(w*z).cos())/(4*w)
    def g(z): return -2*a*z+(3*(3*w*z).sin()+(w*z).sin())/4
    z=R(".545")
    for j in range(6):
        z=(z-g(z)/(-2*a+w*(9*(3*w*z).cos()+(w*z).cos())/4)).mid()
    lo=z-R("1e-48")
    hi=z+R("1e-48")
    require(g(lo)>0 and g(hi)<0,"root bracket")
    z=z+R(0,"1e-48")
    require(R(".545")<z<R(".546") and g(R(2)/3)<0 and w*10/4>2*a,"shape")
    m=f(z)
    require(-a+1/R.pi()<m and -4*a/3+R(".25")<0,"outer")
    require((-(3*w*z).cos()-1)/(4*w)>m,"outer phases")
    require(4*R.pi()*a*z*z*(w*z).cos()>(w*z).sin()**2,"dual")
    return z,m

def alternative(a,z,m):
    # Check upper bound at the extremal phase by an adaptive mesh.
    todo=[(R(0),R(2))]
    p=R.pi()
    w=p/2
    def G(x): return -a*x*x-(p*x).cos()*(w*x).cos()/p
    count=0
    while todo:
        x,y=todo.pop()
        count+=1
        require(count<5000,"mesh overflow")
        if G(x).max(G(y))+6*(y-x)**2/8 < m+R("1e-32"): continue
        mid=(x+y)/2
        todo.extend(((x,mid),(mid,y)))
    # Lower bound in other coordinates, with trial shifts ±z - theta/5.
    k=1-3*w/5
    l=1+w/5
    c=(3*w*z).cos()
    d=(w*z).cos()
    u=(3*w*z).sin()
    v=(w*z).sin()
    def diff(t):
        return (u*(k*t).sin()-v*(l*t).sin())/p
    def W(t):
        return -a*z*z-(c*(k*t).cos()+d*(l*t).cos())/(2*p)-diff(t)**2/(16*a*z*z)
    def dd(t):
        first=(u*k*(k*t).cos()-v*l*(l*t).cos())/p
        sec=(-u*k*k*(k*t).sin()+v*l*l*(l*t).sin())/p
        return ((k*k*c*(k*t).cos()+l*l*d*(l*t).cos())/(2*p)
                -(first**2+diff(t)*sec)/(8*a*z*z))
    require(-a*R(".4")**2>m and -a*R(".1")**2>m,"outside")
    require(R(".1")+p/10<z,"straddle")
    require(dd(R(".05",".05"))>0,"local convexity")
    for j in range(100,1571):
        t=(R(j)+R(".5",".5"))/1000
        require(W(t)>m,"second minimax bound")
    print("Alternative upper mesh nodes",count,"lower boxes",1471)

def loss(a,q):
    h=R(1)/q
    w=R.pi()/2
    return a*h*h/4+(2-(3*w*h/2).cos()-(w*h/2).cos())/(4*w)

if __name__=="__main__":
    with ctx.workprec(240):
        d,b=normalizer()
        a=-d*b
        c=2*a/15
        z,m=extremum(a)
        print("contact",z.str(40),"penalty",m.str(40))
        print("continuum limits",(c+m).str(40),(c+1/R.pi()).str(40))
        print("integer limits",(c-a/4).str(40),c.str(40))
        print("gap in lower limits",(m+a/4).str(30))
        alternative(a,z,m)
        require(1/R.pi()-4*a/9<1/R.pi()-loss(a,2),"grid outer points")
        for q in (1,2,3,4,5,7,9,15,31,63,101):
            print("q",q,loss(a,q).str(16))

