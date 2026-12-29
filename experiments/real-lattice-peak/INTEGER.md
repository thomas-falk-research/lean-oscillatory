# Control experiment at integer frequencies

This is a numerical reconfirmation of the classical integer case. Run
`python3 integer_peak.py`. [The interval counts](results/integer_peak.log)
and [the full calculation](integer_peak.py) use the same arithmetic as
[the real-frequency proof](PROOF.md). They do not input the published
argument-bound constant.

| Quantity | Strict lower endpoint, add $10^{-45}$ for upper endpoint |
|---|---|
| $\sup_{t>0,n\in\mathbb Z} t^{1/3}\lvert F(t,n)\rvert$ | 0.785746870498512861445954273540640779592261484 |
| Unnormalized | 4.936993191878597288615644135269595012624627845 |

The only maximizing site is zero. Its time lies within $10^{-47}$ of
$T_0=0.78366281850347015136028458931813615971105980454994$.
This also gives the sharp constant uniform over nonnegative real Bessel
**orders** if one separately invokes Landau's argument-bound theorem.
Our recheck addresses only the integers.

1. The rational majorants in `tail()` are actually below 4.93 for
   $t\ge20$ or $t\le20,\ |n|\ge24$. At small times start the grid at
   $1/4$ since $2\pi(1/4)^{1/3}<4.93$. The barrier $0.7857467$ times
   $2\pi$ exceeds 4.93.
2. On $[1/4,20]$ the second time derivative of $t^{1/3}F$ has modulus
   at most $3(1/2+8/3+32/9)<24$. The interpolation allowance is therefore
   $3/d^2$ for a time cell of length $1/d$. Bisect cells independently
   at sites $0,\ldots,24$. All surviving cells are at site zero within
   0.001 of $T_0$.
3. At site zero $f=F(t,0)$ is real, $f'=-\Im F(t,1)$ and
   $f''=-(F(t,0)+F(t,2))/2$ by the shift formula. Each derivative
   changes by at most 0.001 throughout this interval by the integral
   derivative bounds. The checker verifies $f>0$ there,
   $(\log(t^{1/3} f))''<-1$ and center gradient magnitude below $10^{-47}$.
   Apply the same concavity argument as for the real case with $\mu=1$
   and compare cubes of positive scores.
