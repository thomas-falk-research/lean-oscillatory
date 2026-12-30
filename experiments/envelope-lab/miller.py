# SPDX-License-Identifier: Apache-2.0
"""Integer recurrence with a residual test for a finite Fourier approximation."""
from functools import lru_cache
from math import gcd, isqrt, factorial
from fractions import Fraction as Q
from targets import require

S=10**32
N=236
P=314159265358979323846264338327950
ERR=Q(1,10**23)

def bound_pi():
    def atan(d):
        a=sum(Q((-1)**j,d**(2*j+1)*(2*j+1)) for j in range(40))
        return a,a+Q(1,81*d**81)
    a,b=atan(5)
    c,e=atan(239)
    require(P<S*(16*a-4*e) and S*(16*b-4*c)<P+1,"Machin")
    require((P+1)**2<10*S**2 and 3*S<P,"pi squared")
    require(Q(2**100,factorial(100))<Q(1,S),"sinc tail")
    require(Q(1,10**25)+(2*N+1)*2*Q(10000,S)<ERR,"error ledger")

def verify(a,j,d):
    require(len(a)==N+1 and 0<=j<=125*d and d>0, "row range")
    require(max(map(abs,a))<=2*S, "coefficients")
    anchor=abs(a[0]+2*sum(a[2::2])-S)
    # Twice the absolute residual at positive modes. Add the outermost mode.
    v=a+[0]
    res=sum(abs(2*d*k*v[k]-j*(v[k-1]+v[k+1])) for k in range(1,N+1))+j*abs(a[-1])
    require((d*anchor+7*res)*10**25<=S*d, "Fourier residual")

@lru_cache(maxsize=6000)
def row(j,d):
    if j==0:
        a=[S]+[0]*N
    else:
        v=[0]*(N+2)
        v[N]=S
        for k in range(N,0,-1):
            v[k-1]=(2*k*d*v[k])//j-v[k+1]
        z=v[0]+2*sum(v[2:N+1:2])
        require(z!=0,"normalization")
        a=[(u*S)//z for u in v[:N+1]]
    verify(a,j,d)
    return tuple(a)

@lru_cache(maxsize=6000)
def sinc(a,d):
    require(2*abs(a)<=d,"reduce")
    num=(P*a)**2
    den=(S*d)**2
    w=y=S
    for k in range(1,50):
        w=(w*num)//(den*2*k*(2*k+1))
        if not w: break
        y+=-w if k%2 else w
    return y

@lru_cache(maxsize=6000)
def weights(m,d):
    k=(m+d//2)//d
    u=m-k*d
    require(u and 0<=m<=N*d,"noninteger column")
    h=sinc(u,d)*u
    if k%2: h=-h
    def w(n):
        v=h if n%4 in (0,3) else -h
        return v//(m-n*d)+v//(m+n*d)
    return (h//m,)+tuple(w(n) for n in range(1,N+1))

def pair(j,m,d):
    require(0<=m<=N*d and 0<=j<=125*d and d>0,"node")
    g=gcd(j,d)
    a=row(j//g,d//g)
    if m%d==0:
        n=m//d
        z=a[n]*S
        return ((z,0),(0,z),(-z,0),(0,-z))[n%4]
    g=gcd(m,d)
    w=weights(m//g,d//g)
    return tuple(sum(a[k]*w[k] for k in range(i,N+1,2)) for i in (0,1))

def icbrt(n):
    if not n: return 0
    z=1<<((n.bit_length()+2)//3)
    while True:
        t=(2*z+n//(z*z))//3
        if t>=z:
            require(z**3<=n<(z+1)**3,"cube")
            return z
        z=t

