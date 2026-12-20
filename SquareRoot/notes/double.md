# Sampling the square-root differences

## The external assertion

`RootSieve.DoubleLargeSieve` is a single explicit proposition, with the two
lists indexed by nonempty finite sets. It is Lemma 8 of O. Robert and
P. Sargos, *Three-dimensional exponential sums with monomials*, J. Reine
Angew. Math. **591** (2006), 1–20,
[pp. 12–13, (6.1)–(6.3)](https://perso.univ-st-etienne.fr/rool6510/robert-2006-crelle.pdf#page=12).
The author's PDF checked here has SHA-256
`9d4e54047488ed6b842e91302584b1c8bd07b7f8dd533493f2910652a7238373`.

The original hypotheses require a real X ≥ 1, two lists of bounded real
coordinates, two lists of complex coefficients of modulus at most 1 and
positive integer list lengths. The closeness test for ordered pairs on
each side is ≤ 1/X, with equal values and repeated indices allowed. The
paper bounds the modulus by a constant times the square root of X times
the two close-pair counts under the same square root. Our parameter takes
the square, enlarges the new constant to at least one and fixes the
coordinate bound at 32. Finite sets supply the index lists in any order.
The quantifiers include all index types of universe 0 and the same bound
is required uniformly. No information on primes, divisors, arithmetic
coordinates, local spacing, weighted correlations or shift sets occurs
in this assumption. The use of arbitrary finite index sets just allows
one to enumerate a list in any order. The assertion is a parameter and
must be discharged to upgrade beyond the conditional L2 standard.

## Derivation in the project

* `DoubleSieve.lean` removes the first list of coefficients by the polar
  decomposition of each inner sum and deals with both empty sets.
* `Divisors.lean` proves the uniform small-power divisor bound, with all
  n up to T⁸ treated simultaneously. `Eligible.lean` counts eligible
  triples by putting w = a − b and separating the event q = ws. In
  this case s divides q, and otherwise r divides the nonzero |q − ws|.
* `Ratios.lean` and `Collision.lean` count all *near* coincidences at once.
  For |y − y′| ≤ 1/X the integral determinant j = ℓc′ − ℓ′c has absolute
  value ≤ 1024 CL/X. Fixing the first triple, ℓ′ and j fixes the positive
  integer ℓd′r′s′. Its four factors lie in its divisor set. These bounds
  hold also at j = 0. Restricting the first triple before this count keeps
  the factor ρ. This argument replaces the separate exact-collision and
  spacing steps in §6 of the manuscript.
* `InnerSpacing.lean` bounds the inner close-pair count by elementary
  differences of square roots. `Phase.lean` proves the factorization
  of the correlation, including the common twist and the exact scale X.
