# Repeated prime factors and the square tail

For \(x\ge1\), \(L=\log(x+1)\ge21.75\), and \(Z\ge23\),
`Ptwo.Repeat.estimate` gives explicit admissible coefficient vectors for
all primes in \([Z,\exp(0.35L))\). The base is exactly \(\sqrt{\log p}\),
and the normalized sum is bounded by the following constant divided by
\(Z-1\).

| Range | \(21.75\le L<40\) | \(40\le L\) |
|---|---:|---:|
| \(23\le Z<37\) | 0.494 | 0.404 |
| \(37\le Z\) | 0.483 | 0.372 |

`Repeat.tail_bound` supplies the remaining charge bound
\(3.41L\exp(-L/3)\). These results have no external hypotheses.

## Verification

* `RepeatCheck` uses divisors of the product of the primes through
  19, or through 31 if \(Z\ge37\), with the uniform radius 36 or 560.
  The kernel sums the floors of a million times
  \(1/[\varphi(d)(1+0.64(d/R)^3)]\). The proof of
  `units_le` checks the direction of rounding. The four lower
  bounds are 4.648 and 5.686 for the first support, 4.737 and 6.162
  for the second.
* `RepeatTheta` proves \(\theta(n)\ge n/2\) for all integers \(n\ge22\).
  Seven inequalities comparing primorials with powers of two cover
  the range through 728. Beyond that, Mathlib's Chebyshev bounds for
  \(\psi\) and \(\theta\) suffice after splitting off the squares and
  cubes in the prime-power sum.
* `RepeatSeries` performs discrete partial summation for an arbitrary
  finite set of primes bounded below by \(b=\lceil Z\rceil\). The
  resulting estimate is
  \(2\log(4)/b-\theta(b-1)/b^2\), bounded above by
  \((2.2726+0.5/Z)/(Z-1)\).
* `RepeatRange` verifies \(R^2\le 2H/p^2\) for every marked prime.
  The window penalty is bounded by 0.64 at both radii. The two summands
  of the remaining charge are bounded together using
  \(\exp(L/60)\ge1.43\) and \(H\ge0.999\exp L\).
* `Repeat` normalizes each weight vector explicitly and applies the
  local cost theorem. All prime factors of the support precede the
  marked prime. The upper estimate applies even if the set is empty.

After `Ptwo.Local`, `Ptwo.BilKGeneral`, `Ptwo.Cells`, and
`Ptwo.ChargeDefs` are built, run

```sh
./run --build Ptwo/RepeatCheck.lean
./run --build Ptwo/RepeatTheta.lean
./run --build Ptwo/RepeatSeries.lean
./run --build Ptwo/RepeatRange.lean
./run --build Ptwo/Repeat.lean
./run test/repeat.lean
```

The test passed. Every printed result uses only `propext`,
`Classical.choice`, and `Quot.sound`.
