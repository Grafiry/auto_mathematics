# Section 4 from the S estimate to Proposition 1

`RootSieve.bilinearBound_of_sBound : SBound → BilinearBound` is checked in
Lean. Its only premise is the internal estimate for the S sum. No literature
parameter for Poisson summation, regularity, decay, or divisor bounds is used.

## Proof map

* `InitialPoisson` constructs the Schwartz map of a smooth compactly
  supported function via `HasCompactSupport.toSchwartzMap`. It applies
  `SchwartzMap.tsum_eq_tsum_fourier` at zero, then reverses the integral
  frequency using the negation permutation. `Real.fourier_real_eq_integral_exp_smul`
  identifies Mathlib's convention with the positive wave after this reversal.
  The Fourier transform is a Schwartz map. Its seminorms yield arbitrary
  integer decay, and comparison with the integer power series of exponent
  minus two proves summability.
* `InitialProgression` takes \(f(x)=W((dx-T^2)/T)\) and checks its
  smoothness and compact support. Translation and scaling of Lebesgue
  measure give the Jacobian \(T/d\). The zero term is exactly
  \((T/d)\int W\). Absolute convergence permits adding opposite frequencies.
  A real weight makes the two terms conjugates. In the norm bound the
  constant phase of each coefficient has modulus one.
* `InitialTail` chooses an integer \(J\) with \(J\eta\ge3\). For a discarded
  positive frequency \(h>H\), where \(d=mn\le4MN\le4T^2\), the argument
  \(u=Th/d\) satisfies both \(u\ge T^\eta/4\) and \(u\ge h/(4T)\).
  Hence \(u^{J+2}\ge Th^2/(16\cdot4^J)\). Including the Jacobian,
  each paired mode costs at most \(C/(dh^2)\). The summable tail is
  bounded by a constant times \(1/d\), uniformly also for \(0\le H<1\).
  This weaker form of the manuscript's arbitrary power decay suffices.
* `InitialIntegral` interchanges finite sums with the common integral.
  Integrability is certified from continuity and compact support.
  On the support of \(W\), eventually \(T^2/2\le T^2+Tv\le2T^2\).
  The factors \(M/m\), \(N/n\) are absorbed into unit coefficients.
  Conjugating both coefficient functions handles the negative frequencies.
  The resulting bound for a truncated block is
  \(2\|W\|_1 T^{1-\delta'}\).
* `InitialBlock` partitions both integer ranges by `Reduce.bands`, extending
  the coefficients by zero on the incomplete final blocks. A block has
  exactly \(MN\) terms so its total truncation error is bounded by a constant.
  If the height is below one the finite sum over positive frequencies is
  empty.
* `Initial` chooses \(\theta=(\eta/8-\delta)/4>0\) and
  \(\delta'=\delta+2\theta<\eta/8\). Each dyadic count is eventually at
  most \(T^\theta\) by `Reduce.card_bands` and `divBudget_eventually`.
  The resulting bound is uniform in both complex coefficient functions.

## Serial reproduction

Build dependencies with the project runner in the indicated order.

```sh
./run --build SqrtBound/Defs.lean
./run --build SqrtBound/MaskDefs.lean
./run --build SqrtBound/BlockDefs.lean
./run --build SqrtBound/Wave.lean
./run --build SqrtBound/Exponents.lean
./run --build SqrtBound/Divisors.lean
./run --build SqrtBound/ReduceDyadic.lean
./run --build SqrtBound/InitialPoisson.lean
./run --build SqrtBound/InitialProgression.lean
./run --build SqrtBound/InitialTail.lean
./run --build SqrtBound/InitialIntegral.lean
./run --build SqrtBound/InitialBlock.lean
./run --build SqrtBound/Initial.lean
./run test/initprobe.lean
./run test/initial.lean
```

Both tests passed. The final theorem and each printed intermediate result
depend only on `propext`, `Classical.choice` and `Quot.sound`.
