# Prime cells, translations and the normalization

The notation `eg` means exp(γ), where γ is Mathlib's
`Real.eulerMascheroniConstant`. Write

\[
 T(y)=e^{-\gamma}\prod_{p<y}\frac p{p-1},\qquad
 T^+(p)=T(p)\frac p{p-1},\qquad V(y)=\frac1{e^\gamma T(y)} .
\]

The product `closedT` uses the weak upper endpoint. The proof in
[Cells](../Ptwo/Cells.lean) handles real endpoints, including the
identities for a prime at the boundary. In particular consecutive
primes have adjacent cells. For such a cell the width is
\(T(p)/(p-1)=T^+(p)/p\). Division by its right endpoint therefore
gives the exact reciprocal prime weight. `PackPrime` also proves
the analogous upper estimate after taking square roots. `EarlyCells`
proves, for any real Z > 2, that each prime q ≥ Z has
\(T(q)/(q-1)\le T(Z)/(Z-1)\). This is induction over the integer
cutoffs. An empty part before the first prime causes no error.

## Proof of the numerical constant

[Gamma](../Ptwo/Gamma.lean) and [GammaNumeric](../Ptwo/GammaNumeric.lean)
give an elementary two-sided estimate without an external decimal
input for γ. To the harmonic sum minus log n add

\[
 -\frac1{2n}+\frac1{12n^2}-\frac{u}{120n^4},\qquad u=0,1 .
\]

As a function of a real variable x > 0, the increment from x to x+1
of the corrected expression has derivative
\(1/(6x^3(x+1)^3)\) for u = 0. For u = 1 it is
\(-(5x^2+5x+1)/(30x^5(x+1)^5)\). Both increments tend to zero.
The two sequences thus bound the same limit from opposite sides.
Use n = 32 and Mathlib's bounds for log 2. A degree-eleven expansion
of the exponential with remainder gives the following certified ranges.

\[
 0.57721566<\gamma<0.57721568,\qquad
 1.7810724<e^\gamma<1.78107245,\qquad
 0.56145947<e^{-\gamma}<0.56145949 .
\]

## Two literature estimates

1. `Ptwo.Rosser23` uses the portion \(2\le x\le10^8\) of
   J. B. Rosser and L. Schoenfeld, *Approximate formulas for some
   functions of prime numbers*, Illinois J. Math. **6** (1962), 64–94,
   [p. 73, Theorem 23, (4.10)](https://denisevellachemla.eu/Rosser-Schoenfeld-1962.pdf#page=10).
   The normalized product over primes at most x lies strictly between
   log x and log x + 2/√x. The lower endpoint 2 is essential, and the
   project makes no use of the printed statement below 2.
2. `Ptwo.AxlerProduct` uses C. Axler, *New estimates for some functions
   defined over primes*, Integers **18** (2018), A52,
   [p. 19, (6.2) and proof of Proposition 9](https://math.colgate.edu/~integers/s52/s52.pdf#page=19).
   Let u = log x and \(e(u)=1/(20u^3)+3/(16u^4)\).
   The parameter is restricted to real x ≥ 50,000,000, above both
   46,909,038 in the display and 46,909,074 in the proof. It uses
   \((1-e(u))T_{\le}(x)\le u\) and
   \(u\le T_{\le}(x)\exp(e(u)+1.02/((x-1)u))\).
   The first follows by taking reciprocals in (6.2). The second
   uses the **exponential bound in the proof** together with the
   bound on the tail −S at the end of the page. The printed (6.3)
   omits the leading 1 in the parenthesis. The parameter does not
   use that display. For clarity, take logarithms in the identity
   defining the Meissel–Mertens constant (5.2). The residual of the
   reciprocal-prime sum in Proposition 7 has absolute value at most
   e(u). The remaining logarithmic tail has magnitude at most
   \(1.02/((x-1)u)\). Exponentiating gives the quoted upper bound
   for the product of \(1-1/p\). Both versions have a closed endpoint.

PDF checksums of the above two scans are respectively
`8e37b06f82e09421bceb2502578c47b61469141f0287e6acedb70e01765ab556` and
`bde3b61a1f69d9dbc17170d1ae7f518e3bce627c5cf8e734e222ce7c3fe6b4e6`.

[Product](../Ptwo/Product.lean) takes the left limit at the real
endpoint y. On the open interval just below y the product has
already stabilized at the strict product. With λ = 1.00001205,
this gives \(\log y\le\lambda T(y)\) for every y > 2.
For \(y\ge\exp(18)\) the absolute error is at most 0.0002 for both
versions. The proof keeps 17.95 as a little room in the logarithmic
hypothesis before taking a left limit. The smaller range is handled
by the first input. This removes the need to sieve odd primes
through 65,659,970 for the product comparison.

## Independent implication from the prime sum

[AxlerBridge.lean](../audit/AxlerBridge.lean) checks an alternative
derivation of the precise parameter `AxlerProduct`. The older inputs
are Axler's (5.2) and Proposition 7 at x ≥ 50,000,000, together with
[Rosser and Schoenfeld, p. 87](https://denisevellachemla.eu/Rosser-Schoenfeld-1962.pdf#page=24)
for the tail after (8.10). If B is the common Meissel–Mertens constant,
define S as B minus γ minus the partial sum of
\(\log(1-1/p)+1/p\). By (5.2) this equals the tail over primes larger
than x. The cited estimate gives
\(-1.02/((x-1)\log x)\le S\le0\).
The Lean test expands the finite product, proves
\(\log T_{\le}(x)=\sum_{p\le x}1/p-B+S\), applies both sides of
the prime-sum estimate and exponentiates in the appropriate direction.
Run `./run audit/AxlerBridge.lean` after the main build.
This check pins the interpretation of the literature input and is
outside the proof import graph.

## Independent finite-range cross-check

After the endpoint issue in [the θ estimate](small.md) we independently
tested the entire finite part of Theorem 23 used here. This check is
additional evidence about the source. The entry point in Lean still
takes the theorem as a parameter.

Run `python3 -E -B audit/published_ranges.py`. The [program](../audit/published_ranges.py)
uses only integer arithmetic, including 60-bit directed enclosures of
logarithms by the series described in [small.md](small.md). It starts
with the two proved bounds in `Ptwo.eg_inv_bounds` and encloses the product
by multiplying by p/(p−1), rounding outwards at each of the 5,761,455
primes up to 10⁸. On each interval of constancy the function log x
increases, and so does log x + 2/√x for x > 1. Test the lower inequality
on each left limit at primes above 2 and at 10⁸, and the upper inequality
at every prime, including 2. The smallest certified lower gap was
at least 0.000029537664 at the left limit at 36,917,099. The largest
computed upper enclosure for √x times the deviation was at most
1.750264 at 113, with room below 2.
