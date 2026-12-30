# SPDX-License-Identifier: Apache-2.0
"""Alternative Airy evaluation from the differential equation, no airy_ai call."""
from flint import arb as R, arb_poly, ctx
from math import factorial
from tail import real
from targets import require,D0,B0

def series():
    w=R(1)/3
    c=[(R(2)/9).root(3)/(2*w).gamma(),-(R(4)/3).root(3)/w.gamma(),R(0)]
    for k in range(3,154):
        c.append(2*c[-3]/(k*(k-1)))
    # Bound the first three omitted terms and geometric tails of value and derivative.
    require(sum(abs(c[j])*2**j*j for j in (151,152,153))<R("1e-95"),"series")
    p=arb_poly(c[:151])
    return p,p.derivative()

def proof():
    p,dp=series()
    err=R(0,R("1e-95"))
    left=real(D0)
    right=left+R("1e-51")
    require(dp(left)+err>0 and dp(right)+err<0,"derivative signs")
    d=left.union(right)
    b=p(d)+err
    require(b>real(B0) and b<R(".675"),"Airy constant")
    print("Gamma series b",b.str(44))
    # Recompute the analytic integral majorant using gamma directly.
    v=R(".18")
    expo=2/R(3).sqrt()
    y=(expo*R(2)/3)*(expo/R(".12")).sqrt()
    integ=0
    for m,f in [(9,R(".000011")),(12,R(".000011")),(15,R(".000001"))]:
        q=R(m+1)/3
        integ+=f*q.gamma()/(3*v**q)
    require(integ*expo*y.exp()/R.pi()<R(".76"),"integrated error")
    # Combined rather than separate signs for the Bessel expansion.
    end=R(-2)
    for i in range(-500,500):
        mid=R(2*i+1)/500
        u=R(1)/500
        z=mid+R(0,u)
        A=p(mid)+err
        Ap=dp(mid)+err
        F=A+R(0,u*abs(Ap)+R("1.35")*u*u)
        G=Ap+R(0,R("2.7")*u)
        zz=z*z
        B=-(4*z*F+zz*G)/30
        C=-(72*zz*F+(40+8*zz*z)*G)/5040+((1600*zz+32*zz*zz*z)*F+(640+320*zz*z)*G)/28800
        # For either sign, the upper bound is monotone in h with |C|.
        y=(abs(F+B/25)-b)*25+abs(C)/25+R(".0016")
        endpoint=1/(R.pi()*(1+z.min(R(0))/25))
        require(y<R(".080") and y+endpoint<R(".406"),"upper envelope")
        end=end.max((y+endpoint).upper())
    print("Alternative upper enclosure",end.str(13))
    # Componentwise bounds for the whole family of endpoint gains.
    lo,hi=R(".347"),R(".546")
    w=R.pi()/2
    require(-d*b/w>lo and -d*b<hi,"family")
    def gradient(z,a):return (3*(3*w*z).sin()+(w*z).sin())/4-2*a*z
    l,r=R(".545"),R(".605")
    require(gradient(l,hi)>0 and gradient(r,lo)<0,"bracket family")
    require(4*R.pi()*lo*l*l*(w*r).cos()>(w*r).sin()**2,"dual family")
    require((-(3*w*r).cos()-(w*r).cos())/(4*w)<R(".064"),"contact value")
    require((-(3*w*l).cos()-1)/(4*w)>-lo*l*l+R(".064"),"remote phase")
    require(-lo*R("1.3")**2+1/R.pi() < -hi/4,"outer z")
    require(1/R.pi()-4*lo/9 < ((3*w/4).cos()+(w/4).cos())/(4*w)-hi/16,
            "grid comparison")
    print("Family inequalities passed")

if __name__=="__main__":
    with ctx.workprec(260):proof()

