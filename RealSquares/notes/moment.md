# The one-variable row integral and its numerical proof

Let j be the [normalized integral of the Dickman function](dickman.md)
and define
\[
 M(x)=2\int_{1/4}^{1} j(x-w^2)\,dw.
\]
This function is used to bound entire rows of the dual quadratic
form. A finite array of unverified integral values would leave a gap.
Here both functions have differential equations with commensurate delays.
The Lean proof checks a polynomial approximation to the pair on every
point of an interval, including the joins.

## An equation for M

Since j is nondecreasing and 1-Lipschitz, M is nondecreasing and
3/2-Lipschitz. It vanishes for x ≤ 1/16. For 1/16 ≤ x ≤ 1, integration
of the linear branch of j up to √x gives
\[
  M(x)=\tfrac43 x\sqrt{x}-\tfrac12 x+\tfrac1{96}.
\]
For x > 1, the derivative under the integral sign is bounded by 1 before
the factor 2, on a neighborhood of x. The identity
\(u\rho(u)=j(u)-j(u-1)\) gives
\[
 \frac{d}{dw}\left[w j(x-w^2)\right]
   = 3j(x-w^2)-2j(x-1-w^2)-2x\rho(x-w^2).
\]
Integrate this last equality, keeping both boundary terms. The result is
\[
 x M'(x)=\tfrac32M(x)-M(x-1)+\tfrac14j(x-1/16)-j(x-1).
\]
The elementary formula on the first interval gives the same equation
on its interior. No derivative at the join x = 1 is needed.
See [Moment](../Ptwo/Moment.lean) and [MomentODE](../Ptwo/MomentODE.lean).

## Residuals and propagation

In the final tables use \(n=512\), \(P=2^{58}\) and the coordinate
\(x=(i+t)/n\), with \(0\le t\le1\). In particular a unit delay
moves exactly 512 cells, and the other delay moves 32. The untrusted
generators [dickman.py](../tools/dickman.py) and
[moment.py](../tools/moment.py) propose polynomials \(J_i(t),A_i(t)\)
of degree at most five approximating \(Pj(x), PM(x)\), respectively.
The zero extensions and all field encodings have explicit definitions.
The word packing is only a way to store natural numbers.

* [DickVerify](../Ptwo/DickVerify.lean) checks 8,192 intervals through
  x = 16. On the first 512 the polynomial is exact. On every other
  interval the value at zero equals the previous value at one.
  The integer coefficient tests imply that
  \[
    |(i+t)J_i'(t)-J_i(t)+J_{i-512}(t)|\le512^2 .
  \]
  The quotient of the error by \(i+t\) has derivative of modulus
  at most one, since the previous error at the shifted argument is at
  most \((i+t-512)^2\). The mean-value theorem then bounds the error
  by \((i+t)^2\) on the entire next cell. [DickEstimate](../Ptwo/DickEstimate.lean)
  exports the conservative rescaled error \(6\cdot10^{-8}\).
  An initial, coarser grid of 1,024 cells had been tested during
  development. Only the final 8,192-cell table is a proof input.
* [MVerify](../Ptwo/MVerify.lean) checks 4,096 intervals through x = 8.
  The initial 32 polynomials are zero. The continuity check is exact.
  On subsequent cells, four times the residual of the above M
  equation is an integer polynomial whose sum of absolute
  coefficients is at most 31,000,000. Thus the residual is at most
  7,750,000 in the P-scaled coordinates. The proof adds the propagated
  errors from both functions. For \(s=i+t\) the comparison polynomial
  is \(B(s)=16384s^2+40s^3\). It satisfies
  \[
    sB'(s)-\tfrac32 B(s)\ \ge       7750000+2s^2+\mathbf1_{s\ge512}B(s),\qquad s\ge32 .
  \]
  The error at the shifted M argument is zero for negative arguments,
  and otherwise at most the last term by induction. For either sign of
  the error E, divide \(\pm E-B\) by \(s\sqrt s\). Its derivative
  is nonpositive, so the bound persists up to the next join.
  [MBarrier](../Ptwo/MBarrier.lean) and [MEstimate](../Ptwo/MEstimate.lean)
  give the uniform rescaled error 0.000011.

The natural-number evaluators [DickEval](../Ptwo/DickEval.lean) and
[MEval](../Ptwo/MEval.lean) select the interval by Euclidean division,
substitute the exact remainder into the polynomial, and enclose rounding
and truncation. Beyond each table the bound follows from monotonicity,
a checked lower endpoint and the total mass bound. In particular,
\(2.67159\le M(x)\le2.67161\) for every x ≥ 8.
The two final `eval` theorems bound the scaled quantities for *any*
positive natural scale and nonnegative natural argument, including the
arguments occurring in the final proof.
