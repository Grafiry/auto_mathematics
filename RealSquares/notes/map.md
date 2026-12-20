# Relationship to the reference paper

The theorem, multiplicities, both open endpoints and the constant 210
are unchanged. The proof uses the original ordered-factor method, a
revised bilinear estimate and new finite certificates. This is an
equivalent proof of the statements in the paper. It does not claim
line-by-line formalization of superseded computer implementations or
of their individual floating-point margins.

| Reference section | Lean argument | Changes and scope |
|---|---|---|
| 1, 8 | [Defs](../Ptwo/Defs.lean), [Integer](../Ptwo/Integer.lean), [entry point](../Ptwo.lean) | The finite set of integers uses floor at the lower end and ceiling at the upper end with strict comparisons. The prime factor list is taken with multiplicity. The code proves exact equality to the count on positive naturals. |
| 2 | [Charge](charge.md), [Gram](gram.md) | The pointwise cover uses the first three factors with multiplicity. Both types of prime-square terms are retained. Gram minimization and the ordered constraints are internal. The normalized dual, six-term series and split inequalities are also supplied. The last few are separate auxiliary theorems. |
| 3 | [Trigonometric weight](trig.md), [local bound](local.md) | The cubic Fourier bound, exact translated lattice sum and all row checks are kernel proofs. The entrywise arithmetic proof uses the signed Ramanujan product. It reduces the finite check by pre-screening all larger possible factors. |
| 4 | [Bilinear bound](bil.md) | Both the original statement and the version with the smaller half-power remainder norm are proved. A binomial argument and then sharper block estimates handle the prime count. |
| 5 | [Product](products.md), [full support](full.md), [earlier primes](early.md), [higher prices](full-price.md) | The original computational recurrence over many prime groups is replaced by deterministic cell transport and an explicit full-support estimate. The verification of weights at period one and at common blocks uses the same Gram feasibility conditions. |
| 6 | [Small arguments](small.md), [small marks and cutoffs](small-wide.md) | The Büthe inequalities handle the initial real interval after 72 verified witnesses. This removes the old half-interval search from the dependency chain. |
| 7 | [Dickman integral](dickman.md), [deterministic measure](cell-mass.md), [small marks](small-marks.md), [moment](moment.md) | The construction retains all relevant one-prime and two-prime marginals. A positive recurrence replaces random occupancy. A simultaneous approximation to two scalar functions avoids repeated integration of the row kernel. |
| 7, 8 | [Repeated primes](repeat.md), [high marks](high.md), [summation](early-sum.md), [assembly](finish.md) | The subdivisions use 19 log-height groups and 72 reciprocal-height panels. The final group is unbounded. Shared cutoff endpoints are included. The certificates are natural-number or integer equalities observed by kernel reduction. |

## Mathematical dependency order

The proof starts with a positive window and a pointwise majorant.
Its cost is bounded separately for small primes, the remaining primes
below \(\exp(0.35L)\), and the primes from that point up to \(x+1\).
For each of the intermediate marked primes, the change to square-root
coordinates is applied inside one row at a time. The same estimate is
applied to full supports with simpler linear entry bounds for the higher
marks. On every common block there is one minimizing vector. The energy
terms for the two repeated-factor cases are then added and all branches
are assembled into one valid charge plan.

Every component of the high and intermediate prices contributes to a
positive integer budget test. The final comparison subtracts the
required 0.005 before testing strict positivity. The bound for the
translated window then gives the strict count with denominator 210.
