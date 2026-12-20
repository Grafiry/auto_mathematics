# Dickman integral and the two ways to include the factor 2

## Literature parameter

`Ptwo.DickmanLaw` is the existence of the ordinary Dickman function ρ
with its defining differential equation and density normalization.
The input comes from R. Arratia, A. D. Barbour and S. Tavaré,
[*The Poisson–Dirichlet Distribution and the Scale-Invariant Poisson Process*,
Combin. Probab. Comput. **8** (1999), 407–416, pp. 408–409](https://www.columbia.edu/cu/simontavare/STpapers-pdf/ABT99a.pdf#page=2),
[DOI](https://doi.org/10.1017/S0963548399003910).
The description after (1.1) gives the initial values and derivative.
The density in (2.5) for parameter 1 and its identification after (2.6)
supply nonnegativity, integral \(e^\gamma\) for ρ, and the renewal
identity. The premise asks for the derivative and renewal identity only
when \(u>1\). It makes no assertion about prime labels, cells, products
of occupancies or the project's norms.

[The basic module](../Ptwo/Dickman.lean) defines
\[
 j(x)=\int_0^{\max(0,x)}\rho(u)\,du,\qquad
 F(t,r)=t j(r/t).
\]
It derives continuity, monotonicity, the exact initial branch and the
identity \(x\rho(x)=j(x)-j(x-1)\) for every positive x. This includes
the endpoint x = 1. Differentiating with t > 0 gives
\(\partial_t F(t,r)=F(t,r-t)/t\), including the separate case r ≤ 0.
[The deterministic construction](cell-mass.md) uses this scalar
differential identity to produce the needed masses. It has no stochastic
process premise.

## Half-step estimate

For \(T_3=T(3)=2e^{-\gamma}\), let
\(B_c(u)=\mathbf1_{u\ge0}/(1+c\exp(-3u))\).
The factor-two split requires a bound on
\(\beta F(T_3,v)\) by the sum of the two capacities at
\(v+\kappa\) and \(v+\kappa-\log 2\), for all v ≥ 0.

[DickmanTail](../Ptwo/DickmanTail.lean) first proves that ρ decreases
weakly on the nonnegative line. Splitting its renewal integral at the
midpoint gives \((2u-1)\rho(u)\ge\rho(u-1/2)\) for u > 1.
Consequently \(\rho((k+1)/2)\ge 1/k!\). Integrating over one
additional half interval bounds
\[
 F(T_3,v)\le 2-\frac{1.1229}{2k!}
 \quad\text{for }v\le k T_3/2 .
\]
This gives a short independent check of the factor-two comparison for
\(c\le0.64\), \(\kappa=0.34\), \(\beta=0.999999\).
[Capacity](../Ptwo/Capacity.lean) checks seven middle cases and
the two end ranges. This version includes the parameters of the paper.

## Stronger version actually used

The formal proof also needs \(c=3\), \(\kappa=0\), with the same β.
[CapacityBoost](../Ptwo/CapacityBoost.lean) verifies it on the 192
intervals of length 1/32 through 6. On the interval starting at i/32
use \(e^{3v}\ge(1098/1000)^i\). The two capacities are increasing in
this exponential with denominators obtained by adding 3 or 24.
The second term can be dropped through i = 22. Starting with i = 23
the lower endpoint exceeds log 2. For the right endpoint, monotonicity
of F in both arguments permits rounding \(T_3\) up to 1.122919 and
using [the integer evaluation of j](moment.md). The bound actually
tested on this compact range is strong enough before multiplying by β.
For v ≥ 6, \(e^{3v}>50,000,000\) gives a bound from below of 0.999999
for each capacity. The unthinned target is at most 2.

For the earlier marked primes the physical squared radius is thereby
allowed up to \(3.33H/p\). The cubic local estimate with the enlarged
coefficient 3 follows from
\(2\cdot0.08\cdot1.203\cdot(3.33)^3\cdot0.415<3\)
when \(R\ge e^3\). This is [SmallWideLocal](../Ptwo/SmallWideLocal.lean).
The special support at p = 3 is handled separately.
