<!--
SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>
SPDX-License-Identifier: CC-BY-4.0
-->

# Explicit bounds for the Hadamard walk

The [sharp scalar bound](SHARP.md) gives constant 1. The [optimal entry constant](ENTRY.md) lies between 1.6293167 and 1.6293168. The scalar maximum occurs at the first step. The scaled entries approach their supremum along sites near the advancing front. The arguments use the Fourier reductions and clipped estimate below and are outside Lean.

## A shorter argument with larger constants

For the [repository conventions](../../OscInt/Statements/HadamardWalk.lean), let $U_t(x)$ be the two by two matrix taking a state at the origin to site $x$ and $K(t,x)$ the scalar kernel. For every integer $t\ge1$ and every site, the following paper argument with a finite integer check gives

$$
 |K(t,x)|<\tfrac32 t^{-1/3},\qquad
 \max_{i,j}|U_t(x)_{ij}|<\tfrac52 t^{-1/3}.
$$

Consequently the componentwise estimate on finitely supported data has constant $5/2$ with the entrywise $\ell^1$ norm. Use translation invariance and sum absolute values. The recorded HW-K bound is $7t^{-1/2}+12t^{-1/3}$ and HW-D and HW-L use $39t^{-1/3}$. Those statements and proofs are unchanged. This calculation has no Lean verification, claim of optimal constants or priority claim.

Run `python3.14 -I experiments/hadamard/exact.py --through 511` from the repository root. The optional `--through 2048` extends the check. The program compares sixth powers as rational numbers. The displayed maxima are rounded. The time limit defaults to 4095 and must be between 1 and 4096. Within the first 511 steps the largest scaled scalar value is 1 at step 1 and the largest scaled entry is about 1.601735 at step 497.

## Fourier conventions and the finite check

Use coefficients against $e^{-ixk}$, with integration divided by $2\pi$. The one-step matrix is $M=\operatorname{diag}(e^{-ik},e^{ik})H$ for the Hadamard coin $H$. Its eigenvalues are $e^{-i\omega}$ and $-e^{i\omega}$ where $\omega=\arcsin(\sin k/\sqrt2)$. Their product is $-1$. Their difference is $\sqrt{2(1+\cos^2 k)}$. Thus the scalar integrand before coefficient extraction is the divided difference of their $t$th powers. Cayley–Hamilton gives $M^t=M\widehat K_t+I\widehat K_{t-1}$, writing $\widehat K_t$ for this integrand. In particular the off-diagonal entries are $K(t,x\pm1)/\sqrt2$.

Put $H_t(x)=2^{(t-1)/2}K(t,x)$. The eigenvalue sum yields
$$
 H_{t+1}(x)=H_t(x+1)-H_t(x-1)+2H_{t-1}(x),\quad H_0=0,\quad H_1=\delta_0.
$$
Only $x=1-t,3-t,\ldots,t-1$ can contribute. Matrix entries vanish outside $x=-t,2-t,\ldots,t$. [The integer check](exact.py) computes $H_t$ and both columns of $2^{t/2}U_t$ separately, comparing the off-diagonal identities and the diagonal relation below. For an integer numerator $N$ and denominator $2^{p/2}$ the sixth power of the scaled magnitude is $t^2 N^6/2^{3p}$. This covers $1\le t\le511$ for the shorter argument. The checker enforces the stronger inequalities even for a shorter run.

For an even weight $A$ used below write
$$
 F_A(x)=\pi^{-1}\int_0^\pi A(k)\cos(xk-t\omega(k))\,dk,\qquad
 u=\omega'=\frac{\cos k}{\sqrt{1+\cos^2 k}},\quad
 W=\sqrt{2(1-u^2)}.
$$
Translating by $\pi$ in the second eigenvalue term gives $K(t,x)=F_W(-x)$ on $t+x$ odd and $\operatorname{tr} U_t(x)=2F_1(-x)$ on $t+x$ even. Reflection about $\pi/2$ gives $F_A(-x)=(-1)^xF_A(x)$ for these two weights. With $D=\operatorname{diag}(1,-1)$, $M'=-iDM$ and cyclicity gives $(\operatorname{tr}M^t)'=-it\operatorname{tr}(DM^t)$. Coefficient extraction gives the two diagonal entries $(1\mp x/t)F_1(-x)$ respectively on their active parity. This also explains the integer check $jU_{11}=(t-j)U_{22}$ at $x=2j-t$.

A normalization check matters when comparing with [Quantum walks and conformal mappings, equations (5)–(7) and Proposition 4](https://arxiv.org/abs/2611.30403). For $t>0$, $m=1$ and $x+t$ odd, the first amplitude there satisfies
$$
 K(t,-x)=\sqrt2\,i^{t-x-1}\widetilde A_1(x,t,1).
$$
Indeed its Fourier integral uses $e^{ixk-it\omega}$ and weight $1/\sqrt{1+\cos^2 k}$. The reflection and support formulas transfer that paper's scalar peak asymptotic to $\max_x |K(t,x)|=2^{5/6}\max\operatorname{Ai}\,t^{-1/3}+O(t^{-1})$. The leading coefficient is about 0.954432. Neither this asymptotic nor a sampled maximum supplies an all-time bound.

## A bounded multiplier for the derivative

Assume now $t\ge512$. By reflection take $v=|x|/t\in[0,1]$ in the phase $\phi=vk-\omega$. Write
$$
 a=1/\sqrt2,\quad T=t^{2/3}\ge64,\quad h=T(a-v),\quad g=\phi'=v-u,\quad q=5/2.
$$
Clip the quotient $A/g$ to the interval $[-T/q,T/q]$, calling the result $B$. At a zero use a one-sided limit. On each side it decreases in $k$. Indeed as a function of $u$ the unclipped derivative has the sign of 1 for $A=1$ and of $1-uv$ for $A=W$. Since $u$ decreases, the total variation is at most $4T/q$, including the possible jump. For $v\ge a$ there is no interior jump and the variation is at most $T/q$.

Decompose $A=gB+(A-T|g|/q)_+$. In the first integral use $tg\cos(t\phi)=(\sin(t\phi))'$. Both endpoint sines vanish by integrality. Integration by parts with the jump included costs at most $4/q$ in $\pi t^{1/3}|F_A|$, or $1/q$ for $v\ge a$. Only the positive residual remains to be bounded.

## The residual integral

With $u$ as variable the weighted densities $A\,|dk/du|$ for $1,W$ are respectively
$$
 \frac1{(1-u^2)\sqrt{1-2u^2}},\qquad
 \frac1{\sqrt{(1-u^2)(a^2-u^2)}}.
$$
Both are even and increasing in $|u|$. On $[0,a)$ both are at most $2^{1/4}/\sqrt{a-u}$. For the larger second one use concavity of $(1-u^2)(a+u)$ and its common endpoint value $a$.

If $A\le M_0$ wherever the residual is positive, it is bounded by $A(1-T|v-u|/Q)_+$ with $Q=qM_0$. Here $Q\le q\sqrt2$ and $2Q<aT$. When $h\ge Q$, moving this tent's center from $v\ge0$ to $a-Q/T$ can only increase the weighted integral. Each horizontal slice stays in $[-a,a]$ and translates right, and the density at its right endpoint dominates that at its left. For $h\le Q$ its support within the domain is already in $[0,a]$.

Consequently, using $z=T(a-u)/Q$, the scaled integral $t^{1/3}\int_0^\pi(A-T|g|/q)_+\,dk$ is at most
$$
 2^{1/4}\sqrt Q\,L(\min(h/Q,1)),\quad
 L(b)=\int_0^\infty(1-|z-b|)_+\,z^{-1/2}\,dz
 =\tfrac43\big[(b+1)_+^{3/2}-2b_+^{3/2}+(b-1)_+^{3/2}\big].
$$
For $b\le1$ differentiation gives the maximum $8/(3\sqrt3)$ at $1/3$. In particular $L(1)=4(2\sqrt2-2)/3$.

* For $A=1$ take $Q=q$. With $v<a$ the scaled diagonal bound is at most $(1+a)[4/q+2^{1/4}\sqrt q\,8/(3\sqrt3)]/\pi<2.45$. For $v\ge a$ use $2[1/q+2^{1/4}\sqrt q\,8/(3\sqrt3)]/\pi<2.11$.
* For $A=W$ and $h\ge q\sqrt2$ take $Q=q\sqrt2$ and use $L(1)$. The scaled bound is $[4/q+2^{1/4}\sqrt Q\,L(1)]/\pi<1.30$.
* Otherwise, positivity first forces $u> a-2q\sqrt2/64$. Hence $W<8/7$ there. Take $Q=20/7$ and the global tent maximum. This gives $[4/q+2^{1/4}\sqrt{20/7}\,8/(3\sqrt3)]/\pi<1.50$.

The displayed inequalities can be checked by squaring positive factors, using $\pi>3.1415$. The scalar estimate covers the shifted off-diagonal entries too. The endpoint cancellation and reflection steps depend on integer sites. A fractional spatial frequency would require a separate calculation.
