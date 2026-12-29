# SPDX-License-Identifier: Apache-2.0
"""A nonnegative-frequency grid comparison at a specific t, centered integral."""
from fractions import Fraction as Q
from flint import arb as R
from tail import real
from fast import precision,Packet,maximize,score
from targets import require

def pick(m,q,s):
    require(type(q) is int and 1<=q<=256 and isinstance(s,(Q,int)),"exact shift, 1 <= q <= 256")
    s=Q(s)%1
    base=int(m.v.mid().floor().unique_fmpz())
    require(abs(m.v-base)<R("1.1"),"center")
    best=None
    arg=None
    for j in range((base-3)*q,(base+4)*q+1):
        x=(j+s)/q
        off=real(x)-m.v
        if abs(off)>2:continue
        z=score(m,off)
        if best is None or z.lower()>best.lower():arg=x
        best=z if best is None else best.max(z)
    require(best is not None,"no grid point")
    return best,arg

def compare(t,q,shift,tol):
    with precision():
        m=Packet(t,tol)
        peak,_=maximize(m)
        u,k=pick(m,q,0)
        v,l=pick(m,q,shift)
        return dict(t=str(t),q=q,offset_in_bins=str(shift),band="nonnegative frequencies",
                    original_witness=str(k),shifted_witness=str(l),
                    original_scaled_miss=(peak-u).str(20),shifted_scaled_miss=(peak-v).str(20),
                    improvement_in_amplitude=((v-u)/m.t).str(20))

if __name__=="__main__":
    import argparse,json
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("time",type=Q)
    cli.add_argument("q",type=int)
    cli.add_argument("shift",type=Q)
    cli.add_argument("--tol",type=Q,default=Q("1e-8"))
    args=cli.parse_args()
    try: print(json.dumps(compare(args.time,args.q,args.shift,args.tol),indent=2))
    except (ValueError,ArithmeticError) as e:cli.error(str(e))
