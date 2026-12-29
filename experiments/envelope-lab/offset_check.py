# SPDX-License-Identifier: Apache-2.0
"""Stress the offset rule on finite profiles using two contours."""
from fractions import Fraction as Q
from flint import acb as C, arb as R, ctx
from targets import require
from grid import sharp
from tail import real,normalizer
from fast import precision,Packet,maximize,score,sample_grid
from offset import pick
from rivals import Alternate,trisection

def direct(m,q,s):
    k=int((m.v*q-real(s)).mid().floor().unique_fmpz())
    out=None
    for j in range(k-2*q-1,k+2*q+3):
        x=(R(j)+real(s))/q
        if abs(x-m.v)>R("2.001"):continue
        z=score(m,x-m.v)
        out=z if out is None else out.max(z)
    return out

def finite_case(t,q,s):
    e=Q("1e-10")
    f=Packet(t,e)
    v=Alternate(t,e)
    main=maximize(f)[0]
    other=trisection(v)
    orig,_=pick(f,q,0)
    shifted,_=pick(f,q,s)
    require(orig.overlaps(sample_grid(f,q)[0]) and orig.overlaps(direct(v,q,0)),"unshifted")
    require(main.overlaps(other) and shifted.overlaps(direct(v,q,s)),"peak or shift")
    diff=shifted-orig
    miss=main-shifted
    print("sample",t,q,s,"t times gain",diff.str(9),"t times miss",miss.str(10))
    return diff,miss

def witness(q,s):
    # Choose the closest cell using reflection if necessary.
    pi=R.pi()
    i=C(0,1)
    with ctx.workprec(400):
        val,p,_=sharp(q,R(1),s)
    h=R(1)/q
    a0=(Q(q-1,2)-s)%1
    if a0>Q(1,2):
        s=(-s)%1
        a0=1-a0
    x0=R(1)/2-real(a0)*h
    l=x0-h/2
    r=x0+h/2
    def D(z):return z.sin_pi()*C(-z/2).exp_pi_i()/pi
    w=D(x0+p*h/2)-((1-p)*D(l)+(1+p)*D(r))/2
    phase=w.conjugate()/abs(w)
    d,b=normalizer()
    v=x0+(phase*(D(l)-D(r))).real/(-2*d*b*h)
    def residue(t):
        u=t+d*t.root(3)-v
        return u-4*((u+2)/4).floor()
    t=2*pi*10**17-phase.arg()
    for n in [1,7,226,364913,1990414,87213303,788900555]:
        dx=2*pi*n
        best=abs(residue(t))
        for sign in (-1,1):
            delta=residue(t+sign*dx)-residue(t)
            step=int((-residue(t)/delta+R(".5")).floor().unique_fmpz())
            u=t+sign*dx*step
            if abs(residue(u))<best:t,best=u,abs(residue(u))
    t=Q(int((t*10**18).floor().unique_fmpz()),10**18)
    gap=finite_case(t,q,s)[1]
    require(abs(gap-val/q**2)<R("1e-6"),"limiting phase")
    print("limit", (val/q**2).str(13),"phase mismatch",abs(residue(real(t))).str(6))

if __name__=="__main__":
    with precision():
        ds=[finite_case(t,3,Q(1,2))[0] for t in (4096,4097,4098,4099,10**6,10**12)]
        require(any(d>0 for d in ds) and any(d<0 for d in ds),"need both signs")
        for q,s in [(2,Q(0)),(3,Q(1,2)),(3,Q(3,4)),(3,Q(0)),(6,Q(1,2)),(7,Q(1,2))]:
            witness(q,s)
        print("Offset checks passed")
