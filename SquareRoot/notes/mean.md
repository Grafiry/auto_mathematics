# The exponent calculation and uniformity

Fix the small loss parameter η and then 0 < δ < η/2 for the transformed
mean. All statements below use the one scale T. The list of eligible
triples depends on q. No step moves a supremum over q outside an average.

## Exact scales

The structure `Frame` records the four integer scales and their equalities
to real powers of T. The theorem `exps_exists` recovers its parameters from
every block entering `OffBound`. The real scale H₀ is rounded down to H,
and Q₀ is rounded down to Q. The upper bound 1 ≤ D ≤ N is preserved even
if the last band is extended to 4D. On a hard block, v ≥ 0, the inequalities
in `Exponents.lean` and `FrameBounds.lean` imply, once T^η ≥ 2,

* 2R ≤ K, 1 ≤ Q ≤ K, Q ≤ Q₀ ≤ 2Q,
* CL ≤ FQ₀/K and K² ≤ FQ₀,
* F ≥ K, F ≤ M², and 1 ≤ H.

The dual range consists of positive integers from L/128 to 128L, both
ends included. It is allowed to be empty. For a valid triple the positive
denominator c is between C/4 and 4C. The stationary parameter xk/c lies
between MF/8 and 32MF. These are inequalities over the actual block
members, including boundary points.

## Counting and averaging

Let Y = T^ε, where ε = (η−2δ)/11. We take T large enough that Y
dominates the double large sieve constant in squared form, 2³⁶, and
1 + log(8T). The elementary divisor lemma applies with budget Y for
all integers through T⁸. The [two close-pair estimates](double.md)
lead, at X = 2q√(xL/(CK)), to the bounds

* outer count ≤ 2²³ Y⁵ ρ CL (1 + CL/X),
* inner count ≤ 512 K (1 + K/X).

Here Fq/K ≤ X ≤ 4Fq/K. For the sum of absolute correlations at q
we get at most Y⁴ G √(Q₀/q), where G = √(ρ CL F Q₀).
This is `Frame.corr_bound`. The telescoping inequality on successive
square roots gives ∑₁≤q≤Q 1/√q ≤ 2√Q. The total of these correlations is
at most 4Y⁴GQ. The factor ρ is retained inside G. All statements hold
uniformly in the unit complex sequence common to the outer indices.

## Normalization

Apply the discrete [shift theorem](mask.md) on each row, with the
original multiplicities, then use Cauchy over the at most 2048 CL
rows. Theorem `Frame.aggregate` gives the following bound for the
root mean V.

    V² ≤ Y¹⁰ ((CL K W)² / Q₀ + CL K W² G).

Write U = √F N². The exponents of the two terms in parentheses after
division by U² are at most −η and −27η/2. The two identities in
`Exps.first_eq` and `Exps.second_eq` are polynomial identities in the
exponents and are evaluated on the entire admissible region. The sum
costs a factor two, which is at most Y. Since 11ε = η−2δ, this proves
V ≤ U T^(−δ). The hypothesis δ here is internal. After transforming
back to the original form and applying Cauchy, the exported estimate
`RootSieve.bilinear` allows every 0 < δ < η/8.

The fixed η precedes the threshold in T. The threshold does not depend
on the endpoints, on the triples, on the real center x, or on the
complex coefficients. No numerical vertex enumeration, finite-precision
comparison or decision by an external optimizer is needed.
