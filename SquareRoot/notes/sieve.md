# Section 2 of the square-root interval paper

## What has been checked

`RootSieve.sieveTransferEventual` proves the bound with every positive error for
all sufficiently large **real** arguments. `RootSieve.sieveTransferUpper` proves
the real limsup bound with constant 3. Both theorems have three explicit
premises. The first two are the literature statements below. The third,
`RootSieve.BilinearBound`, is Proposition 1 of this project. The top-level proof discharges it with `RootSieve.bilinear`.
There is no assumption here about primes in short intervals.

## The two external parameters

1. `RootSieve.Sieve.MertensProduct` is the reciprocal form of Mertens' product
   theorem. The precise endpoint and error term are given by M. Sariols Quiles,
   *Sieve Theory and Applications*, Universitat de Barcelona, 6 September 2017,
   [Theorem A.6, printed p. 69, last display](https://diposit.ub.edu/server/api/core/bitstreams/2de3e408-da0a-443d-929f-672ba53447e2/content#page=73).
   See also the proof references there to Cojocaru–Murty, pp. 65–67 and
   Nathanson, *Additive Number Theory. The Classical Bases*, pp. 165–166.
   For real \(y\ge2\), with \(p<y\), the product
   \(Q(y)=\prod (1-1/p)^{-1}\) differs from \(e^\gamma\log y\) by a bounded
   absolute error. The error bound is uniform for \(y\ge2\).
   `gammaExp` uses Mathlib's `Real.eulerMascheroniConstant`. This classical
   theorem replaces the paper's expository derivation of Mertens' formula.

   A second source is J. B. Rosser and L. Schoenfeld, *Approximate formulas
   for some functions of prime numbers*, Illinois J. Math. **6** (1962),
   64–94, [p. 70, Theorem 8 (3.28) and Corollary 1 (3.30)](https://denisevellachemla.eu/Rosser-Schoenfeld-1962.pdf#page=7).
   The scan has SHA-256
   `8e37b06f82e09421bceb2502578c47b61469141f0287e6acedb70e01765ab556`.
   With the primes at most x and x > 1 their two bounds give an absolute
   error at most exp(γ)/log x. Approach y from the left, including y = 2.
   The finite product then stabilizes at the product over primes strictly
   below y. The uniform additive constant exp(γ)/log 2 suffices. This
   implication from the published inequalities has a separate Lean check
   in [MertensBridge.lean](../audit/MertensBridge.lean). It is an
   alternative justification of the one Mertens premise.

2. `RootSieve.Sieve.IwaniecUpper` is the upper half of H. Iwaniec, *A new form
   of the error term in the linear sieve*, Acta Arith. 37 (1980), 307–320,
   [Theorem 1, (1), (2), (7), (9), pp. 308–309](https://matwbn.icm.edu.pl/ksiazki/aa/aa37/aa37127.pdf#page=2),
   [doi:10.4064/aa-37-1-307-320](https://doi.org/10.4064/aa-37-1-307-320).
   The scanned PDF used for the formula check has SHA-256
   `a6a962b15345953fe522160e0323df2bee9b29a93102c9fba2ad2c9b047d70e9`.
   The input is restricted to the set of all primes, constant multiplicative
   density \(\omega(d)=1\), dimension one, finite sets of positive integers,
   and \(0<s\le3\), where \(s=\log(MN)/\log y\). These specialize the original
   prime set, multiplicative density with \(0\le\omega(p)<p\), and finite
   sequence of integers. On this range the printed identity gives
   \(F(s)=2e^\gamma/s\). Each prime is at least 2. The positive number
   \(X\) is independent of the divisor, and the remainder in the paper's
   convention is the number of multiples minus \(X/d\).
   The exact conditions \(K,L>1\), (1) and (2) for every \(2\le w<y\),
   \(0<\epsilon<1/3\), \(M,N>1\), \(2\le y\le\sqrt{MN}\) appear explicitly.
   Formula (2) has denominator \(\log(3w)\). The printed main term error is at
   most an absolute constant times
   \(\epsilon+\epsilon^{-8}e^{K+L}(\log(MN))^{-1/3}\).
   There is one signed bilinear form for each positive
   \(\ell<\exp(8\epsilon^{-3})\). Both individual divisibility restrictions
   \(m\mid P(y)\), \(n\mid P(y)\) are kept. The optional stronger joint
   restriction after (9) is unused. Coefficients have absolute value at most
   one and are uniform in the sequence and \(X\), as stated immediately
   below (9). Formula (9) prints m < M and n < N. Set the corresponding
   coefficient to zero at equality whenever a cutoff is integral to obtain
   the weak endpoints in `upto`. The proof in the source on pp. 315–318,
   especially (19), (23), (25), (30) and (31), uses the usual divisibility
   remainder also for products with repeated prime factors.

The parameter propositions and their constituent definitions are in
`SqrtBound/SieveInputs.lean`. They receive proofs as arguments, with no
declaration of new axioms. The power sum in (2) is indexed by \(a+2\)
for \(a\in\mathbb N\). The identity \(p<\lceil y\rceil\iff p<y\) for
natural \(p\) is checked by `mem_smallPrimes`.

## Internal proof

* `SieveDensity` proves (1) from the reciprocal product, including bounded
  \(w\), using \(Q(w)\ge1\). For (2) the geometric tail telescopes over all
  integers in \([\lceil w\rceil,\lceil y\rceil)\) and is at most
  \(1/(\lceil w\rceil-1)\le6/\log(3w)\). The same product estimate proves
  \(\log y/Q(y)\to e^{-\gamma}\).
* `SieveWeights` proves the real-weight transition directly. Uniformity in
  (9) permits applying the same inequality to each singleton with
  \(x=X/\sum_j w_j>0\), multiplying by \(w_j\ge0\), and summing. This is
  exact by linearity and avoids the manuscript's rounding limit. Each of
  the two individual divisor masks is absorbed into its own coefficient.
  This direct use of (9) also avoids a coprimality multiplier.
* `SieveCover` constructs a smooth majorant equal to one on the closed
  interval \([0,1]\) and of integral at most \(1+\eta\). It uses a Mathlib
  bump centered at \(1/2\), with inner radius \(1/2\) and outer radius
  \((1+\eta)/2\). For \(T\ge1\) it gives a finite positive-integer
  window, nonzero weight mass, and the exact two-sided progression sum by
  injective reindexing. The prime-counting difference uses the set
  difference of two `Nat.primesLE` sets. The interval is \((T^2,T^2+T]\).
* `SieveLimit` fixes the same \(\eta\in(0,1/100)\) for sieve accuracy,
  smoothing and exponent losses, and takes \(\delta=\eta/16\).
  With \(\alpha=2/3-4\eta\) the level is \((T^\alpha)^2\) and \(s=2\).
  The normalized bilinear error is a constant times
  \(\log T/T^\delta\), which tends to zero. If the sieve error constant is
  \(C\), the limiting bound is at most
  \(2(1+\eta)e^{-\gamma}(e^\gamma+C\eta)/\alpha\), tending to 3.
  The choice of \(\eta\) precedes the choice of \(W\) and the threshold
  in \(T\). No uniformity as \(\eta\) tends to zero is assumed.
* `Sieve` uses \(T=\sqrt z\) for every sufficiently large real \(z\).
  Eventual nonnegativity of the prime ratio supplies the real limsup
  coboundedness hypothesis.

## Serial reproduction

Run these commands in the SquareRoot project with the pinned dependencies.
The two test files print the declarations, auxiliary definitions and axioms.

```sh
./run --build SqrtBound/Defs.lean
./run --build SqrtBound/SieveInputs.lean
./run --build SqrtBound/SieveDensity.lean
./run --build SqrtBound/SieveWeights.lean
./run --build SqrtBound/SieveCover.lean
./run --build SqrtBound/SieveLimit.lean
./run --build SqrtBound/Sieve.lean
./run test/sieveprobe.lean
./run test/sieve.lean
```

The two transfer theorems use only `propext`, `Classical.choice` and
`Quot.sound` according to `#print axioms`. This check does not discharge
the three explicit hypotheses.
