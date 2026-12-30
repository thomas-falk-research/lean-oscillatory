# SPDX-License-Identifier: Apache-2.0
"""Airy normalizer, expansion bounds, and the half-infinite exclusion."""
from flint import arb as R, ctx
from math import factorial
from targets import require,D0,B0
from fractions import Fraction as Q

def real(x):
    return R(x.numerator)/x.denominator

def normalizer():
    k=R(2).root(3)
    require((k*real(D0)).airy_ai(1)>0 and (k*real(D0+Q(1,10**51))).airy_ai(1)<0,
            "Airy root")
    d=real(D0)+R("5e-52","5e-52")
    b=k*(k*d).airy_ai()
    require(real(B0)<b<R(".675"),"b")
    return d,b

def exterior(b):
    pi=R.pi()
    require(3/(2*pi)<b,"right cone")
    require((2*(R(9)/5).root(4)+1)/(2*(2*pi).sqrt())<b,"left, low")
    require((2/pi).sqrt()/(R(15)/4).root(4)+3/(32*pi)<b,"left, high")
    require(1/pi<R(".319"),"sine")

def budget():
    a=1/R(3).sqrt()
    L=2*a
    require((R(11)/24-1/R(16))*a>R(".22"),"real decay")
    require((R(1)/18)/(1-R(1)/60)<1/R(16),"sinh")
    h1,h2,h3=R(".018"),R(".0006"),R(".000011")
    for n,u in ((5,h1),(7,h2),(9,h3)):
        require(L**n/factorial(n)/(1-L**2/((n+1)*(n+2)))<u,"sine")
    require(h1**3/6<R(".000001") and h1*h2<h3,"quadratic and cubic")
    s=(2*a/R(".12")).sqrt()
    require((2*a*s-R(".04")*s**3).exp()<11,"linear tilt")
    v=R(".18")
    loss=R(0)
    for m,c in [(3,h3),(4,h3),(5,R(".000001"))]:
        lo=factorial(m-1)/(3*v**m)
        hi=factorial(m)/(3*v**(m+1))
        bound=(lo**2*hi).root(3)
        exact=R(3*m+1)/3
        require(exact.gamma()/(3*v**exact)<bound,"moment")
        loss+=c*bound
    loss*=11*L/R.pi()
    require(loss<R(".8"),"integrated error")
    require(R(".22")-2*a/25>R(".17") and 4*a/9-2*a/25>R(".20"),"cut at r")
    require((25-2)*a>R(".17")*25,"vertical")
    poly=1+h1*5**5/25+(h2*5**7+h1**2*5**10/2)/625
    require(poly<6 and 2*5**7*R("-21.25").exp() < R(".001"),"tails")
    require(5**6*6*R(-25).exp()/13<R(".001"),"extended integrals")
    print("Cubic remainder coefficient",loss.str(10),"plus <0.002 tails")

def airy_jet(x,u):
    # Taylor with |A''| <= 2.7 on [-2,2].
    k=R(2).root(3)
    a=k*(k*x).airy_ai()
    ap=k*k*(k*x).airy_ai(1)
    z=x+R(0,u)
    v=[a+R(0,abs(ap)*u+R("1.35")*u*u),ap+R(0,R("2.7")*u)]
    for n in range(9):
        v.append(2*z*v[n]+(2*n*v[n-1] if n else 0))
    return z,v

def envelope(b):
    h=R(1)/25
    high=R(-1000)
    for i in range(-256,256):
        z,v=airy_jet(R(2*i+1)/256,R(1)/256)
        B=-v[5]/120
        C=-v[7]/5040+v[10]/28800
        # The true A has modulus <= b independently of Taylor overestimation.
        p=(v[0]-b)*25+B
        m=(-v[0]-b)*25-B
        cap=p.max(m)+h*abs(C)+h*h
        require(cap < R(".080"),"J tail")
        end=1/(R.pi()*(1+h*z.min(R(0))))
        high=high.max((cap+end).upper())
    require(high<R(".406"),"real tail")
    print("Upper bound, all t >= 125, within two scaled radii",high.str(12))

def localization():
    # Certify that s within two of the Airy center suffices at r>=16.
    d,b=normalizer()
    for i in range(-256,256):
        z,v=airy_jet(R(2*i+1)/256,R(1)/256)
        B=-v[5]/120
        C=-v[7]/5040+v[10]/28800
        # The strict comparison accounts for the complete endpoint.
        rest=abs(B)+abs(C)/256+R(1)/65536
        if -141<=i<=-65:
            require(v[0]>R(".59") and 2*z*v[0]<R("-.56") and rest<R(".18"),"local shape")
        else:
            require(256*(abs(v[0])-b)+rest+R(".33")<R("-.62"),"remote detuning")
        if -108<=i<=-100:
            require(2*z*v[0]>R("-1.3") and rest<R(".10"),"nearest bin")
    require((R(2)/R.pi()).sqrt()/(R(15)/4).root(4)+3/(32*R.pi()) < b-R(".01"),"low exterior")
    require((2*(R(9)/5).root(4)+1)/(2*(2*R.pi()).sqrt()) < b-R(".01"),"very low")
    require(R(".18")+R(".33")-R(".28")*4<R("-.60"),"outside width")
    require(-R(".65")/4-R(".10")-R(".33")>R("-.60"),"nearest")
    print("Localization inequalities passed")


if __name__=="__main__":
    with ctx.workprec(230):
        d,b=normalizer()
        print("d",d.str(46),"b",b.str(46))
        exterior(b)
        budget()
        envelope(b)
        localization()
        print("Tail inequalities passed")


