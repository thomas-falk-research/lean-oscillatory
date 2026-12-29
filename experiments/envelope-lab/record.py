# SPDX-License-Identifier: Apache-2.0
"""Midpoint record of a sinusoidal phase modulation. Coordinates are exact."""
from math import factorial
from fractions import Fraction as Q
import json
from flint import acb as C, arb as R
from reference import legacy
from fast import precision,real,I
from targets import require

def image(t,x,r):
    n=legacy.airy_order(r)
    j=legacy.airy_bessel(r,(x-t)/r,n) if n else legacy.contour(t,x,r)
    return C(x/2).exp_pi_i()*j

def endpoints(t,m,x):
    low=x.min(m-x)
    require(low>4000,"edge too close")
    total=C(0)
    fac=C(1)
    for k in range(10):
        if k:
            fac*=(-I*t)*(2*k-1)
            rem=3*abs(fac)/(low*(low*low-k*k)**k)
            if rem*t<R("1e-14"):
                pad=R(0,rem)
                return ((-I*t).exp()*total+C(pad,pad))*x.sin_pi()/R.pi(),k
        value=R(0)
        for l in range(-k,k+1):
            partial=R.pi()/(m*((x-l)/m).sin_pi())
            value+=(-1)**(k-l)*partial/(factorial(k+l)*factorial(k-l))
        total+=fac*value
    raise ArithmeticError("endpoint truncation")

def finite(time,M,freq):
    require(isinstance(time,(Q,int)) and isinstance(M,int) and isinstance(freq,(int,Q)),
            "exact time, integer sample count and exact frequency")
    require(4096<=time<=10**18 and 1<=M<=10**21,"range")
    x=abs(freq)
    require(abs(time-x)**3<=8*time,"primary frequency")
    reflected=abs(M-x-time)**3<=8*time
    require(reflected or M-x>=Q(5,4)*time,"reflected frequency outside supported bands")
    with precision():
        t=real(time)
        r=t.root(3)
        v=real(x)
        z=image(t,v,r)
        if reflected: z+=(-1)**(M+1)*image(t,M-v,r)
        k=0
        if x.denominator!=1:
            y,k=endpoints(t,R(M),v)
            z+=y
        e=R(0,R(-400).exp())
        z+=C(e,e)
        require(z.is_finite() and z.rad()*t<R("1e-11"),"width")
        return z,k,reflected

def literal(t,M,x):
    """Definition without FFT. Intended only for small validation cases."""
    require(M<=100000,"work cap")
    t,x=real(t),real(x)
    s=C(0)
    for j in range(M):
        a=R(2*j+1-M)/M
        s+=(I*(t*a.cos_pi()+R.pi()*x*a)).exp()
    return s/M

def midpoint(t,M,x):
    """Pair opposite time samples before summing."""
    require(M<=100000,"work cap")
    t,x=real(t),real(x)
    z=(I*t).exp() if M%2 else C(0)
    for j in range(M//2):
        u=R(M-1-2*j)/M
        z+=2*(I*t*u.cos_pi()).exp()*(x*u).cos_pi()
    return z/M

def report(t,M,x):
    with precision():
        z,k,double=finite(t,M,x)
        a=legacy.turning(t,x)[0]
        return dict(t=str(t),samples=M,frequency=str(x),images=1+int(double),moments=k,
                    midpoint=z.str(27),continuous=a.str(27),
                    magnitude=abs(z).str(20),absolute_change=abs(z-a).str(20),
                    radius=z.rad().str(7))

if __name__=="__main__":
    import argparse
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("time",type=Q)
    parser.add_argument("samples",type=int)
    parser.add_argument("frequency",type=Q)
    args=parser.parse_args()
    try: print(json.dumps(report(args.time,args.samples,args.frequency),indent=2))
    except (ValueError,ArithmeticError) as e:parser.error(str(e))

