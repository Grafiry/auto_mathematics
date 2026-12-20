# The finite initial range and both strict endpoints

The sole external proposition for this step is `Ptwo.Buthe`, the two
inequalities (1.6) and (1.7) of J. Büthe, *An analytic method for
bounding ψ(x)*, [Theorem 2, p. 2 of version 2](https://arxiv.org/pdf/1511.02032v2#page=2).
The first Chebyshev function includes the upper endpoint. In Lean it
is `Chebyshev.theta`, with its standard Mathlib definition.

Only **integer arguments** are allowed in the premise. A warning
in [the footnote on (1.6) in Appendix B.3](https://arxiv.org/abs/2611.37544)
points out a failure for real arguments just below 1427. We checked it
directly. At 1426.9, the 224 primes contribute less than
1352.822749527900 to θ, so the difference exceeds 1.95 times the
square root. The [rational calculation](../audit/buthe_endpoints.py)
uses the logarithm expansion on [1,2] with a geometric tail. It also
checks the preceding integer. This diagnostic is independent of the
Lean proof. The integer inequalities used below are the restrictions
of (1.6) and (1.7) to integer inputs, retaining the bounds on their
respective domains.

For 37 ≤ x set r = ⌈x²⌉ and t = ⌈(x+1)²−1⌉. Then
\(x^2\le r<x^2+1\) and \((x+1)^2-1\le t<(x+1)^2\).
Provided (x+1)²−1 ≤ 10¹⁹ one has 1423 ≤ t ≤ 10¹⁹ and
1 ≤ r ≤ t. Subtract the bound at r from the bound at t. Every prime
in this difference belongs to the required open interval and contributes
at most 2 log(x+1). The resulting lower bound is strictly larger than
0.1x−2.95, which exceeds 2(x+1/2)/210. This gives the desired count
over this entire range. The rational endpoint log(x+1) ≤ 87/4 is covered
by comparing exp(87) with 10³⁸. The proof uses Mathlib’s proved upper
bound for the base of the natural exponential.

For 1 ≤ x < 37 put k = floor x. The 36 cases each have two verified
prime witnesses. When x² ≤ k(k+1) use the prime in (k(k+1),(k+1)²).
Otherwise take the prime between (k+1)² and (k+1)(k+2), using the fact
that the integer upper endpoint can be decreased by one. This includes
x = 1, all integer x in range and equality at each split. The helper
`tools/small.py` only chooses witnesses. `Ptwo/PrimePairs.lean` proves
their primality and both strict comparisons inside Lean.

This argument replaces the longer initial finite table in the reference
paper. Both inequalities use a previously published finite-range
theorem. The term `Large` in this part of the source denotes the remaining
internal estimate for log(x+1) ≥ 21.75. It is discharged by `Finish.large`, `Early.result` and `Finish.exactRows` at the top level.

## Cross-check of the published integer range

On [p. 15 of the source](https://arxiv.org/pdf/1511.02032#page=15),
the paragraph after the proof of Lemma 1 derives both estimates using
the intervals [10⁷, 5·10¹⁰], [5·10⁸, 32·10¹²] and
[32·10¹², 10¹⁹], and attributes the smaller values to direct computation.
The problem with 1426.9 lies in that smaller range.

We separately repeated the integer portion of that computation on
[1, 10⁷]. Run the following from the project directory.

```sh
python3 -E -B audit/buthe_endpoints.py
python3 -E -B audit/buthe_integers.py
```

The [integer check](../audit/buthe_integers.py) sieves 664,579 primes.
On each plateau of θ the function √t − θ(t)/√t increases, so one tests
the lower bound at 1 and at primes, and the upper bound just before the
next prime, as well as at the last integer. For a prime p write p as
2ᵏy with 1 ≤ y < 2. Compute log y and log 2 using
\(2\sum_{j=0}^{14}r^{2j+1}/(2j+1)\), with \(r=(y-1)/(y+1)\)
or r = 1/3, and tail at most \(2/(31\cdot3^{31}(1-1/9))\).
All terms are nonnegative. Integer floor and ceiling at scale 2⁶⁰
give enclosures throughout Horner evaluation. The extremal outward
bounds for the two normalized comparisons were 0.407864247 from
below at 3,445,943 and 1.937832899 from above at 1,426.
Only the separate integer comparisons with 0.05 and 1.95 enter the
test. These two diagnostics are additional evidence about a literature
input. Neither Python file is used in the proof graph. The explicit
parameter ranges in the public Lean declarations remain unchanged.
