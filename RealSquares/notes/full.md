# Full squarefree support and prices

## Published input

The only outside input specific to this calculation is
`Ptwo.Full.RamareAkhilesh`. It is a weakened form of O. Ramaré and
P. Akhilesh, *Explicit averages of non-negative multiplicative functions:
Going beyond the main term*, Colloquium Mathematicum 147 (2017),
275–314, [DOI](https://doi.org/10.4064/cm6080-4-2016).
The [published article](https://www.impan.pl/shop/en/publication/transaction/download/product/92047)
uses the inclusive integer condition $d\le D$ in (1.1) on p. 276, with
the coprimality condition vacuous at $q=1$. Theorem 1.2 on p. 277
prints the constant 3.95 for $D\ge1$, while its proof on p. 311
mentions a value 3.9800… . We use the absolute value inequality with
4 in the abstract on p. 275 for D > 1. This avoids depending on the
reversed letters in the description of starred O notation on p. 276.
The case D = 1 is immediate from the value 1 of the sum and the
displayed range for the additive constant.
The endpoint $D=1$ is included in Theorem 1.2. The decimal interval
$[1.33258227,1.33258228]$ for the additive constant contains the
digits after Theorem 1.1. The [authors' version](https://ramare-olivier.github.io/Maths/InequalityGfunctions-CM-5.pdf)
also gives the inclusive convention and the same decimal prefix.

The explicit proposition asserts the existence of one such constant
C for which $|G_1(D)-(\log D+C)|\le4/\sqrt D$ for all real $D\ge1$.
It is used as an explicit parameter. No statement about a smoothed
sum, Gram entry, or finite mesh is part of that premise.

## Formulae and interfaces

Write $F_k(c,r)$ for `Ptwo.Full.F k c r`, on squarefree integers
$d\le\exp r$ with weight
$1/[\varphi(d)(1+c\exp(k(\log d-r)))]$.
The same fixed $k,c$ are used at every shifted argument. The quantity
is zero at negative r and equals $1/(1+c)$ at zero. The proofs
`obj_cubic`, `obj_half`, and `obj_plain` give the exact norm conversions.

* `J_bounds` and `Hpair_lower` are unconditional. The proof of the
  one-prime shift keeps an extra predicate stable under multiplication
  by the prime. Applying this to divisibility by a second, distinct
  prime gives the two-prime inequality.
* `cubic_tight` has error
  $4(1+c/5-c^2/(11(1+c)))\exp(-r/2)$ about
  $r+C-\log(1+c)/3$ for $0\le c\le1.55$. The simpler theorem
  `cubic` uses 5 in place of the coefficient.
* `half` has error $(4+2c(1+r))\exp(-r/2)$ about
  $r+C-2\log(1+c)$ for all $c\ge0$.
* `regime_price` and `regime_shift` supply the inequalities used in
  the row estimate. The cubic shift upper constant is 1.26 and the
  half-power constant is 1.25. The lower bound at a nonnegative shifted
  argument s is s when the unshifted radius has $r\ge3$.

For cubic weights the following lower bounds add the constant in the
second column to r, with the applicable row coefficient fixed first.

| Range of r | Lower constant |
|---|---:|
| $[0.346,0.694)$ | 0.14 |
| $[0.694,1.1)$ | 0.52 |
| $[1.1,1.5)$ | 0.60 |
| $[1.5,2)$ | 0.65 |
| $[2,3)$ | 0.80 |
| $[3,3.5)$ | 0.98 |
| $[3.5,5)$ | 1.09 |
| $[5,10)$ | 1.14 |
| $[10,16)$ | 1.15 |
| $[16,\infty)$ | 1.185 |

The half-power coefficient 0.2 has lower constant 0.963 for $r\ge19$.

## Checked numerical reduction

The analytic proof uses Abel summation in logarithmic coordinates.
For $u=c\exp(k(t-r))$ the rate is $ku/(1+u)^2$. An explicit primitive
for the smooth main term and a second identity for the propagated
error preserve the lower boundary correction. For $k=3$ the elementary
upper bound $u/(1+u)\le u-u^2/(1+c)$ yields the sharper coefficient
above. For $k=1/2$ the product $u\exp(-t/2)$ is constant.

Below $\exp r=32768$ two integer loops are evaluated by the Lean
kernel. The fine mesh has step $1/64$ below 64. The second mesh has
unit step from 64 onward. `FullDen` proves the exact denominator
evaluator by trial division. `FullPrefix` reconstructs the moments
of degrees 0, 1, 2, 3, 6 and 9 at each grid point.
Corrected harmonic sums enclose the logarithms. The integer scale
is $10^{10}$. The signed polynomial residual for the cubic lower
bound is the nonnegative square $u^2(2u-1)^2/9$ after clearing the
denominator. Square-root weights use $2\sqrt z\ge3z-z^2$ on $[0,1]$.
For the shortest radii the original rational expression is summed
directly. `FullTableLimits` converts all integer checks to real
bounds and `FullTable` covers the two grids, including their shared
endpoint. No untrusted numerical file or native evaluator is needed.

## Reproduction

After the common modules `GramDefs`, `GammaNumeric` and `Cells`, run

```sh
./run --build Ptwo/Fixed.lean
./run --build Ptwo/FullPriceDefs.lean
for name in Defs Support Shift Entries Kernel Abel Primitive Estimate Remainder Bounds Numeric Den TableCalc Prefix Log Mesh Poly PolySum TableLimits TableVerified Table ''; do
  ./run --build "Ptwo/Full${name}.lean" || exit 1
done
./run test/chargeFullAudit.lean
```

The 21 inspected declarations use only `propext`, `Classical.choice`,
and `Quot.sound`. The two concrete finite verifications report
`propext` alone.
