# Mapping the paper to the Lean proof

The reference statement concerns every sufficiently large real center and
the limit superior as the center tends to infinity. The proof in this
directory establishes that statement and the paper's bilinear estimate
with the same exponents. Its auxiliary lemmas are chosen for formal
verification. The following table distinguishes the exact conclusions
from changes in the route to those conclusions.

| Section | Verified in Lean | Difference from the manuscript |
|---|---|---|
| 1 | `SqrtBound.lean`, `Defs` | The conclusion is expanded in both exported theorems, including the real endpoints. The proposition quantifies over the window, parameters, center and both coefficient sequences. |
| 2 | [Sieve](sieve.md) | Use the ordinary signed bilinear form with separate masks from Iwaniec (9). The uniform coefficients allow multiplication of singleton estimates by real weights. This avoids the auxiliary approximation by integer weights and the Möbius coprimality integral. |
| 3 | [InitialPoisson](initial.md), [VD](vdc.md) | First Poisson uses mathlib directly. A published generic van der Corput theorem gives a different transform error. The reciprocal specialization, endpoint choices, restrictions and use of that error are proved. The standalone stronger asymptotic expansion from the paper is not asserted by this code. |
| 4 | [Initial](initial.md), [Reduce](reduce.md), [Amp](amp.md), [Off](off.md) | Integer bands use an extended terminal band. The diagonal is bounded by a divisor count. Mellin inversion gives a common unit coefficient in the k sum. The use of an arbitrary common twist is justified by the double large sieve. |
| 5 | [Mask](mask.md) | Average over a translate of the congruence support, then use a finite Fourier expansion on a no-aliasing period. The common support and shift difference restrictions are kept before Cauchy. |
| 6 | [Collision and sampling](double.md) | A divisor argument counts eligible triples using signed differences. Count all close pairs with their multiplicities by an integer determinant. The published double large sieve replaces the paper's auxiliary calculus proof of a sampling inequality. |
| 7 | [Exponents, Average, Mean](mean.md) | Both exponent identities hold throughout the full region. Integer and real scales, the empty dual list, small transform parameter and losses in the uniform bounds are handled at the point of use. |

In particular the manuscript's use of a pointwise second derivative
bound for an intermediate estimate is redundant in the checked proof.
When the dual range is empty the transformed main term is zero, and
the term M/F in the error is instead controlled using the pointwise
multiplicity bound. The proof uses no explicit finite starting threshold.
