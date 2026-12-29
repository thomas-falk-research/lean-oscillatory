# SPDX-License-Identifier: Apache-2.0
"""Floating discovery for t times the residual. No proof decisions."""
from numpy import arange, cbrt, exp, pi, sin, abs, argmax, arctan, argsort, array
from scipy.special import jv, roots_laguerre, roots_legendre
from scipy.optimize import minimize, minimize_scalar

b=.6748850964304774965
a=.8086165174655018141
lag, lw=roots_laguerre(48)
z, gw=roots_legendre(120)
gx=(z+1)*(pi/2)
from numpy import cos, cosh
def score(t,x):
    if t<15 or x<6:
        return t*abs((exp(1j*t*cos(gx))*cos(x*gx))@gw)/2-b*cbrt(t)**2
    h=(exp(-1j*t*cosh(lag/x))@lw)/x
    return t*abs(jv(x,t)*exp(1j*pi*x/2)+sin(pi*x)*h/pi)-b*cbrt(t)**2

if __name__=="__main__":
    for n in range(10):
        y=minimize_scalar(lambda t:b*cbrt(t)**2-t*abs(jv(n,t)),bounds=(max(.001,n),n+1.6*cbrt(n+1)),method="bounded")
        print("integer",n,y.x,-y.fun)
    for lower,upper,step in [(0,15,.08),(15,64,.1),(64,200,.1),(200,512,.1),(512,1024,.15)]:
        ts=arange(lower+step,upper,step)
        rows=[]
        for t in ts:
            center=t-a*cbrt(t)
            xs=arange(max(0.,center-1.6),center+2,.06)
            if t<15:
                vals=abs(cos(xs[:,None]*gx)@(exp(1j*t*cos(gx))*gw))*t/2-b*cbrt(t)**2
            else:
                h=(exp(-1j*t*cosh(lag/xs[:,None]))@lw)/xs
                vals=t*abs(jv(xs,t)*exp(1j*pi*xs/2)+sin(pi*xs)*h/pi)-b*cbrt(t)**2
            rows.append((max(vals),t,xs[argmax(vals)]))
        taken=[]
        for val,t,x in sorted(rows,reverse=True):
            if any(abs(u-t)<1 for u in taken): continue
            ans=minimize(lambda w:-score(*w),[t,x],method="Nelder-Mead",bounds=[(lower,upper),(0,upper+3)],tol=1.e-9)
            taken.append(t)
            print("real",lower,"%15.9f %15.9f %15.12f"%(*ans.x,-ans.fun))
            if len(taken)>=6:break

