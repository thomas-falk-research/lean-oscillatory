# SPDX-License-Identifier: Apache-2.0
"""Retrospective independent error-budget checks for the two contours."""
from fractions import Fraction as Q
from math import factorial
from flint import arb as R, ctx

def check(ok):
    if not ok:
        raise ArithmeticError("contour inequality")

def rational():
    # z = x + iy on/in the parameter-two ellipse, center 4, semiaxes 5,3.
    # Split the ellipse at x = 7. Beyond 7, |y| <= 12/5.
    im3 = max(3*7**2*3, 3*9**2*Q(12,5))
    # |1+i/2| < 9/8. Uniform |z| <= 9.
    L = Q(9,8)
    W = 9*L
    check(L**2 > Q(5,4))
    gamma = Q(11,48)*54+im3/24+Q(2001,1000)*W+W**5/(120*256*(1-W**2/(42*256)))
    check(gamma < 61)
    # e < 11/4, e > 27/10, pi > 3. Include the two discarded contours.
    low = sum(Q(1,factorial(k)) for k in range(6))
    check(Q(27,10)<low and low+Q(7,6*factorial(6))<Q(11,4))
    err=64*L/(16*3)*Q(11,4)**61/2**224+2*Q(10,27)**94
    check(err<Q(1,10**39))
    # Cauchy circle for |rho| <= max(1/6,sqrt(2)/8).
    check(Q(578,1000)**2>Q(1,3) and Q(1415,1000)**2>2)
    tilt=Q(578,1000)*(Q(81,100)+Q(201,100)*2*Q(1415,8000))
    check(tilt<1 and 8-512*Q(215,1000)<-100 and 1-192*Q(215,1000)<-40)
    print("Rational upper bounds passed",float(gamma),float(err),float(tilt))

def balls():
    L=R("1.25").sqrt()
    W=9*L
    rem=W**5/(120*256*(1-W**2/(42*256)))
    b=R(11)*54/48+R("583.2")/24+R("2.001")*W+rem
    e=64*L*b.exp()/(16*R.pi()*2**224)+2*R(-94).exp()
    check(b<61 and e<R("1e-39"))
    tilt=(R(".81")+R("2.01")*R(2).sqrt()/4)/R(3).sqrt()
    check(tilt<1)
    print("Ball upper bounds passed",b.str(13),e.str(13),tilt.str(13))

if __name__=="__main__":
    rational()
    with ctx.workprec(220):
        balls()
