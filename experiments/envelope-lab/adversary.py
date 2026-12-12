# SPDX-License-Identifier: Apache-2.0
"""Cross-check all threshold decisions and the large-time constants."""
from fractions import Fraction as Q
from flint import arb as R, ctx
from targets import require,cases
from threshold import BUP,choices
from tail import real,normalizer
from fast import precision,Packet,score
from rivals import Alternate

def check():
    d,b=normalizer()
    require(real(BUP)>b,"upward rounding")
    for raw in [".2",".1",".05",".01",".001"]:
        e=Q(raw)
        ans=choices(e)
        for t,bb,cc,lo in [(ans[0],R(".675"),R(".59"),64)]+[
                (ans[j],real(BUP),R(c.low)+R("1e-44"),low)
                for j,c,low in zip([1,2,4],cases,[1,64,1])]:
            for n in [t-1,t]:
                if n<lo:continue
                value=bb/R(n).root(3)+cc/n
                require(value<real(e) if n==t else value>real(e),"decision")
    # Cross-check physical constants in the interpolation remainder at the worst r.
    pi=R.pi()
    a=1/R(3).sqrt()
    L=2*a
    maxlog=2*a/3*(a/R(".30")).sqrt()
    require(maxlog.exp()<2,"curvature tilt")
    require((R(4096)/4064)*(5*pi/4+2/R(4064)+2/(pi*4064**2))<4,"endpoint derivative")
    require(L**3/pi*2/R(".36")<3,"J second derivative")
    require(8*L/pi*R(2).exp()*2<50,"power remainder")
    require(3*R(10)**18*R(-100).exp()<R("2e-25"),"saturation")
    # Force high-accuracy checks at both supported ends of the interval.
    for t in (4096,Q(40960000001,10**7),10**18):
        x=Packet(t,Q("1e-11"))
        y=Alternate(t,Q("1e-11"))
        for s in [R("-2.0099"),R(0),R("2.0099")]:
            require(score(x,s).overlaps(score(y,s)),"edge")
    print("Thresholds, curvature, precision floor, and band edges passed")

if __name__=="__main__":
    with precision():check()
