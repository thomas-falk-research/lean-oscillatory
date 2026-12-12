# SPDX-License-Identifier: Apache-2.0
"""Sharp asymptotic loss measured in units of 1/t. See GRID.md."""
from fractions import Fraction as Q
from flint import acb as C, arb as R, ctx
from targets import require
from tail import normalizer,real

def endpoint_gain(kappa):
    if kappa is None:return R(1)
    require(isinstance(kappa,(int,Q)) and kappa>2,"samples per unit t must exceed two")
    z=R.pi()/real(kappa)
    return z/z.sin()

def mismatch(q,shift):
    require(isinstance(shift,(int,Q)),"use an exact bin offset")
    s=Q(shift)%1
    require(q>=2 or s==0,"shifted results require q >= 2")
    x=(Q(q-1,2)-s)%1
    return 2*min(x,1-x)

def sharp(q,g,shift=0):
    require(type(q) is int and 1<=q<=10**18,"frequency subdivision")
    d,b=normalizer()
    a=-d*b
    pi=R.pi()
    beta=pi/(4*q)
    upper=a/4+g*q*q*(2-(3*beta).cos()-beta.cos())/(2*pi)
    dist=mismatch(q,shift)
    if not dist:return upper,R(0),upper
    phase=C(-real(dist)/q).exp_pi_i()
    def E(l,p):
        s,t=(l*p).sin_cos()
        y,z=l.sin_cos()
        return C(t-z,s-p*y),C(-l*s,l*t-y)
    def value(p):
        r,rp=E(3*beta,p)
        w,wp=E(beta,p)
        z=r.conjugate()+phase*w
        dz=rp.conjugate()+phase*wp
        f=g*q*q/(2*pi)
        return a*(1-p*p)/4+f*abs(z),-a*p/2+f*(z.conjugate()*dz).real/abs(z)
    lo,hi=R(0),R(9)/20
    require(not value(lo)[1]<0 and value(hi)[1]<0,"bracket")
    for _ in range(248):
        p=((lo+hi)/2).mid()
        u=value(p)[1]
        if u>0:lo=p
        elif u<0:hi=p
        else:
            # F'' < -a/2 for the scaled objective. Bound distance from the zero.
            lo,hi=(p-2*u.abs_upper()/a).lower(),(p+2*u.abs_upper()/a).upper()
            break
    p=lo.union(hi)
    ans=value(p)[0]
    require(ans.is_finite() and ans.rad()<R("1e-29") and p<R(".45"),"scaled enclosure")
    return ans,p,upper

def report(q,kappa=None,shift=0):
    with ctx.workprec(400):
        g=endpoint_gain(kappa)
        val,p,up=sharp(q,g,shift)
        return dict(q=q,offset_in_bins=str(shift),band="nonnegative frequencies",kappa="continuum" if kappa is None else str(kappa),
                    gain=g.str(25),limsup_scaled_miss=(val/q**2).str(25),
                    q_squared_times_limit=val.str(25),position_in_half_cells=p.str(25),
                    universal_upper_limit=(up/q**2).str(25))

if __name__=="__main__":
    import argparse,json
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("q",type=int)
    cli.add_argument("--kappa",type=Q)
    cli.add_argument("--shift",type=Q,default=Q(0),help="bin offset for nonnegative frequencies only")
    args=cli.parse_args()
    try: print(json.dumps(report(args.q,args.kappa,args.shift),indent=2))
    except (ValueError,ArithmeticError) as e:cli.error(str(e))
