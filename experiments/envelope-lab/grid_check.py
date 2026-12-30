# SPDX-License-Identifier: Apache-2.0
"""Tests of the all-grid reduction. Run from this directory."""
from fractions import Fraction as Q
from math import factorial
from flint import acb as C, acb_poly, arb as R, ctx
from grid import sharp
from sampling import span
from tail import normalizer
from targets import require

def algebra():
    pi=R.pi()
    c=3*pi/8
    require(9*(c/2).sinc()**2/10>R(".800"),"center")
    require(1-R(".45")**2<R(".800"),"remote")
    require(9*c.sinc()/10>R(".705"),"normalization")
    require((9*c+c/3)/30<R(".367") and (9*c*c+c*c/9)/60<R(".211"),"moments")
    require(-2*R(".705")+4*R(".45")*R(".367")+R(".211")+R(".367")**2/R(".705")<0,"curvature")
    require((R(".45")+R(4)/9)/c.sinc()<R("1.15"),"alignment")
    a=R(".347")
    b=pi/32
    phi=R("1.15")*b
    require(phi<R(".114") and (4*b+3*phi)/4<R(".185"),"small spacing")
    require((phi.cos()*(3*b).cos()+(4*b).cos()*b.cos())/(2*pi)>R(".295"),"intercept")
    require(phi+3*pi*R(".30")/2<pi/2 and pi/8<2*a,"central interval")
    require(3*pi*R(".30")/2-phi>R("1.29") and 3*pi*R(".75")/2+phi<2*pi-R("1.29"),"middle arc")
    require((1+R("1.29").cos())/(2*pi)<R(".21"),"middle profile")
    require(R(".295")-a/256-R(".185")**2/(4*a)>R(".26"),"middle line")
    require(R(".295")+a*(R(".75")**2-1/R(256))-R(".185")*R(".75")>1/pi and
            2*a*R(".75")>R(".185"),"far line")
    require(a*(16-R(1)/16)-4>1/pi and 8*a>1,"coarse exterior")
    print("Analytic constants passed")

def coarse():
    # Keep both angles correlated. Test direct and harmonic forms
    # on different subdivisions of the entire allowed rectangle.
    pi=R.pi()
    for q in range(2,8):
        h=R(1)/q
        b=pi*h/4
        low=R(10)
        nums=[k for k in range(-8*q+1,8*q,2) if abs(k)>1]
        for mode in [0,1]:
            n,m=([(96,64),(55,37)] if q==2 else [(20,20),(13,15)])[mode]
            trig={k:((3*b*k).sin_cos(),(b*k).sin_cos()) for k in nums+[1]}
            (s3,c3),(s,c)=trig[1]
            for i in range(n):
                theta=b*(R("1.75")*(i+R(".5",".5"))/n-R(".60"))
                u,v=theta.sin_cos()
                for j in range(m):
                    angle=theta-4*b*(j+R(".5",".5"))/m
                    w,z=angle.sin_cos()
                    for k in nums:
                        add=R(".347")*(k*k-1)*h*h/4
                        if mode==0:
                            def f(t):
                                return ((theta-3*b*t).cos()+(angle+b*t).cos())/(2*pi)
                            val=add+((1-k)*f(-1)+(1+k)*f(1))/2-f(k)
                        else:
                            (x,y),(r,t)=trig[k]
                            val=add+((c3-y)*v+(k*s3-x)*u+(c-t)*z+(r-k*s)*w)/(2*pi)
                        require(val>0,("competitor",mode,q,k,i,j,val))
                        low=low.min(val.lower())
        print(q,"competitor margin",low.str(8))

def series(q,g,a,ratio=1):
    # Work in cycles relative to x=1/2. Evaluate both residuals as one
    # complex series in p after analytically subtracting the chord.
    pi=R.pi()
    w=pi/4
    i=C(0,1)
    poly=[C(0)]*86
    for j in range(2,86):
        t=w*w*(w/q)**(j-2)*((i*(-3))**j+(i**j)*(-i*pi*ratio/q).exp())/factorial(j)
        poly[j]+=t
        poly[j%2]-=t
    poly=acb_poly(poly)
    err=R("1e-105")
    require(4*2*(3*w)**2*(3*w/q)**84/factorial(86)<err,"series tail")
    def f(p):
        return a*(1-p*p)/4+g*(abs(poly(p))+R(0,err))/(2*pi)
    l,r=R(0),R("0.45")
    for _ in range(236):
        u=(2*l+r)/3
        v=(l+2*r)/3
        # Keep the Airy constant correlated in the difference.
        diff=a*(v-u)*(v+u)/4+g*(abs(poly(u))-abs(poly(v))+R(0,2*err))/(2*pi)
        if diff>0:r=v
        elif diff<0:l=u
        else:
            require(abs(diff)<a*(v-u)**2/4,"unresolved")
            l,r=u,v
    p=l.union(r)
    return f(p),p,f(R(0))

def trials():
    d,b=normalizer()
    a=-d*b
    for q in [1,2,3,4,5,6,7,8,9,10,12,16,24,32,48,64]:
        exact=sharp(q,R(1))[0]/q**2
        for base in (2,3):
            previous=span(q,base)[0]
            require(exact.overlaps(previous),"full search")
    print("32 all-cell checks passed")
    cnt=0
    for g in [R(1),2*R.pi()/(3*R(3).sqrt()),R.pi()/2]:
        for q in [2,4,6,8,10,16,64,1000,10**7,10**18]:
            x,p,cap=sharp(q,g)
            y,u,central=series(q,g,a)
            require(x.overlaps(y) and p.overlaps(u) and y.rad()<R("1e-37"),"series versus derivative")
            if q<=1000:require(x>central and cap>x,"midpoint")
            cnt+=1
            if q>=10**7:
                diff=q*q*(cap-x)/g
                require(abs(diff-9*R.pi()**3/1280)<R("1e-12"),"parity coefficient")
                print("gain",g.str(7),q,"parity",diff.str(14),"scaled position",(p*q*q).str(14))
            if q in (2,4) and g==1:
                print("q",q,"best",(x/q**2).str(20),"center",(central/q**2).str(20),"p",p.str(20))
    print(cnt,"series and derivative checks passed")
    cnt=0
    for g in [R(1),R.pi()/2]:
        for q in [2,3,4,5,6,7,8,11,1000,10**18]:
            center=Q(1,2) if q%2 else Q(0)
            last=None
            for j in range(5):
                s=center+Q(j,8)
                x,p,cap=sharp(q,g,s)
                y,u,_=series(q,g,a,1-R(j)/4)
                require(x.overlaps(y) and p.overlaps(u),"shift")
                require(x.overlaps(sharp(q,g,1-s)[0]),"reflection")
                if last is not None:require(x>last,"monotone in offset distance")
                last=x
                cnt+=1
                if g==1 and q==3:print("q3",s%1,(x/q**2).str(18))
    print(cnt,"offset and reflection checks passed")

if __name__=="__main__":
    with ctx.workprec(420):
        algebra()
        coarse()
        trials()
