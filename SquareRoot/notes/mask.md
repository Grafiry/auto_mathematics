# Section 5 of the square-root interval paper

The theorem `RootSieve.shiftBound : RootSieve.ShiftBound` is in
`SqrtBound/Mask.lean`. Its proof uses the exact definitions in
`SqrtBound/MaskDefs.lean`. The constant is 16875. No external theorem
parameters are used in this section.

## Proof and interface

All variables in the finite statement are natural numbers. The hypotheses
are $H,Q,r,s\ge1$, $Q,r\le K$, $s\le4r$ and $\gcd(r,s)=1$.
The index set may be any subset of the inclusive interval $[K,4K]$.
The amplitudes are arbitrary complex numbers of norm at most one, with
no continuity or phase hypotheses.

* `MaskCount` proves `Mask.shiftData_exists`. Put $R=\min(H,r)$.
  Choose $c\bmod r$ maximizing the number of $0\le j\le Q$ for which
  $j\equiv c+as\pmod r$ for some $0\le a<R$. Each index belongs to
  at least $R$ translates. Thus $r|J|\ge R(Q+1)$, even if the
  expected number of shifts is small. The difference of two selected
  indices satisfies the exact `eligible` predicate. Every translated
  nonzero summand has $0\le k\le4K$ and
  $k+c+Hs\equiv ds\pmod r$ for some $0\le d\le2H$.
  Counting by the quotient of $k$ upon division by $r$ and by this
  residue gives $r|\mathcal K|\le15KR$. In particular
  $Q|\mathcal K|\le15K|J|$.
* `MaskDifference` proves `Mask.twisted_block`. Cauchy on the common
  support precedes extension of the sum of squares. The correlation
  uses both endpoint restrictions exactly. Every strict difference
  occurs at most once per fixed starting shift. The two orientations
  give the factor 2. The diagonal contribution per shift is bounded by
  $4K+1$. A unit twist contributes only its $q$-th power.
* `MaskWeighted` proves `Mask.of_expansion`. The weighted sum is
  translated exactly on the common support before insertion of a
  finite Fourier expansion. A coefficient mass at most
  $15L^2(1+H/r)$, where $L=1+\log(2+H+K+r+s)$, suffices.
  The final constant is $15\cdot5\cdot15^2=16875$.
* `MaskRoots` proves the discrete orthogonality relation and the chord
  bound $4\min(j,N-j)/N\le|\exp(2\pi i j/N)-1|$.
  `MaskKernel` places a closest sample first and bounds all remaining
  reciprocal distances by two harmonic sums. It proves the uniform
  bound $H+2N(1+\log N)$ for a translated grid of $N$ points.
  The elementary analytic inputs include Mathlib's
  `Real.le_sin_mul` and `harmonic_le_one_add_log`.
* `MaskSpectrum` and `Mask` use a discrete period $rN$ with
  $N=4H+4K+1$. Both $h_1s$ and $h_2r+k$ are strictly below this
  period. Orthogonality therefore enforces literal equality. Writing
  a frequency as $a+Nb$ with $0\le a<N,0\le b<r$ gives one
  $N$-point grid for the second kernel and a rotated $r$-point
  grid for the first. Multiplication by $s$ permutes the latter.
  The two bounds, divided by $rN$, give the stated mass budget.
* `MaskMult` separately proves `RootSieve.mult_le` and
  `RootSieve.mult_le_nat` by injecting each pair into the possible
  quotients of its first coordinate by $r$.

## Reproduction

Run from the project directory after building `SqrtBound.Defs` and
`SqrtBound.MaskDefs` in the pinned environment.

```sh
for name in Count Mult Difference Weighted Roots Kernel Spectrum ''; do
  ./run --build "SqrtBound/Mask${name}.lean" || exit 1
done
./run test/maskAudit.lean
```

The audit prints the definition, checks the exact theorem type, and
reports the dependencies of ten declarations. The observed dependencies
of every declaration are `propext`, `Classical.choice`, and `Quot.sound`.
This validates the finite restricted-shift step independently of the
remaining sections of the paper.
