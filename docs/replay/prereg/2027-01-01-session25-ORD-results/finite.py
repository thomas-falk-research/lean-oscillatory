# SPDX-License-Identifier: Apache-2.0
"""Finite walk checks of the SixSites example using exact complex rationals."""
from fractions import Fraction as Q
from math import factorial
import sys

if not __debug__:
    raise SystemExit("Assertions required")

def multiply(x,y):
    a,b=x
    c,d=y
    return (a*c-b*d,a*d+b*c)

def add(x,y):
    return tuple(a+b for a,b in zip(x,y))

def cyclic(p):
    # Physical H with +1 weight -1+i/2 and +2 weight 1/3+i/5.
    # Numerators for -i times the physical weights with denominator 30.
    h={0:(0,-10),1:(15,30),-1:(-15,30),2:(6,-10),-2:(-6,-10)}
    vec=[(1,0)]+[(0,0)]*(p-1)
    terms=[]
    for n in range(17):
        terms.append(tuple(Q(a,30000**n*factorial(n)) for a in vec[1]))
        new=[(0,0)]*p
        for j,x in enumerate(vec):
            for k,w in h.items():
                i=(j+k)%p
                new[i]=add(new[i],multiply(w,x))
        vec=new
    return terms

print(sys.version)
v5,v6,v40=map(cyclic,(5,6,40))
assert v5[:2]==v6[:2] and v5[2]!=v6[2] and v6[:3]==v40[:3]
assert v6[3]!=v40[3]
print("differences in degree 2 (five vs six)", add(v5[2],tuple(-i for i in v6[2])))
M=Q(132,30000)
err=M**17/factorial(17)/(1-M/18)
for n,vals in [(5,v5),(6,v6),(40,v40)]:
    a,b=map(sum,zip(*vals))
    p=a*a+b*b
    print(n,"finite center",float(a),float(b),float(p),"radius majorant",float(err))
    if n==6:
        assert Q(9999,20000000)<a-err<a+err<Q(10021,20000000)
        assert Q(19979,20000000)<b-err<b+err<Q(20021,20000000)
        assert Q(999,10**9)<(a-err)**2+(b-err)**2<(a+err)**2+(b+err)**2<Q(2001,10**9)
print("ok")
