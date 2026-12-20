# The reciprocal transform in Section 3

The checked theorem `RootSieve.reciprocalBound_of_vandehey` takes one
explicit literature premise, `RootSieve.VD.Vandehey12`, and returns the
full statement `RootSieve.ReciprocalBound` from `TransformDefs.lean`.
All functions, ranges, endpoint estimates and phase identities specific
to this problem are proved inside Lean.

## Literature premise

J. Vandehey, *Error term improvements for van der Corput transforms*,
[Q. J. Math. **65** (2014), 1461–1502](https://doi.org/10.1093/qmath/hat040).
The version audited for numbering and formulae is [arXiv:1205.0090v1](https://arxiv.org/abs/1205.0090v1),
[Theorem 1.2 and (2)–(4), printed pp. 3–4](https://arxiv.org/pdf/1205.0090#page=3).
The normalization and half weights of formula (1) are on printed p. 1.
The checked scan has SHA-256
`3aca5828929bd2e9389c101194d84fc671422ff81f80b8b75c8cce16790730d3`.
Theorem 1.2 is Vandehey's presentation of the result of Karatsuba and
Korolev. The optional strengthening below (4) is unused.

In `VDInput.lean`, \(a<b\) are real, \(M,F,U>0\), and the letter \(F\)
denotes the source's \(T\). A common comparison constant \(K\ge1\)
bounds both ratios of \(M\) and \(b-a\). The phase \(f\) and amplitude \(g\)
are real. Their derivative functions are supplied explicitly with
`HasDerivAt` at each point of the closed interval, including its endpoints,
and continuity of the highest derivative there. This requires ordinary
derivatives at both endpoints. Each lower derivative is continuous by
differentiability. The hypotheses are

\[
 F/K\le M^2 f''\le KF,\qquad M^3|f'''|,\ M^4|f^{(4)}|\le KF,
 \qquad |g|,\ M|g'|,\ M^2|g''|\le U.
\]

The first bound guarantees a positive second derivative. Constants in
the three amplitude bounds are absorbed into \(U\). The parameter
requires that \(f'(a)<f'(b)\) and that a supplied function \(X\) is the
unique inverse of \(f'\) over the entire real derivative range.
The application proves both facts.

Both sums use the exact integer interval from the ceiling of the lower
limit to the floor of the upper limit. An integer endpoint contributes
half its summand. The dual phase is \(f(X(r))-rX(r)+1/8\) and the dual
amplitude is \(g(X(r))/\sqrt{f''(X(r))}\).
`distZ` is the absolute difference from the nearest integer computed by
Mathlib's `round`. Ties give the same distance for either nearest integer.
For \(p=f'(a)\) or \(p=f'(b)\), the term \(E(p)\) in (4) equals zero
if this distance is zero and equals
\(\min(M/\sqrt F,1/\operatorname{dist}(p,\mathbb Z))\) otherwise.
Combining the two big-O constants gives the exact input bound

\[
 C(K) U \left(E(f'(a))+E(f'(b))+\log(f'(b)-f'(a)+2)
              +M/F+F/M^2+1\right).
\]

The existential constant \(C(K)\ge1\) is quantified before any endpoint,
scale or function. The assumption contains no project-specific reciprocal
sum, stationary phase or dyadic range.

## Internal specialization

Write \(Y=xk/c\), \(MF/8\le Y\le32MF\), \(M,F\ge1\).
Set \(f(t)=Y/t\), \(g(t)=\psi(t/M)\), \(J=Y/M^2\).

* `VDGeometry` constructs the inverse \(X(r)=\sqrt{Y/(-r)}\) for negative
  slopes. For a positive \(u\), set \(s(u)=u/4\) below 2 and
  \(s(u)=\lfloor u\rfloor\) otherwise. Then
  \(u/4\le s(u)\le u\) and \(E(-s(u))\le4/u\). The choices
  \(a=X(-s(64J))\), \(b=X(-s(J/16))\) put the endpoints in
  \([M/8,M/4]\) and \([4M,8M]\). The proof checks the inverse equation,
  uniqueness on the full interval and the width hypotheses.
* `VDDerivatives` verifies all derivatives up to order four for \(f\) and
  two for \(g\). A common \(K=40{,}000{,}000\) covers the entire interval,
  including the fourth derivative bound at \(M/8\). The scale \(U\)
  depends only on \(\psi\) and is chosen from continuous bounds for
  \(\psi,\psi',\psi''\) on \([0,8]\).
* `VDError` proves \(E(f'(a))\le M/F\), \(E(f'(b))\le512 M/F\),
  and \(\log(f'(b)-f'(a)+2)\le2048+\log(2+F)\).
  Thus the full parenthesis is at most \(3000\,\mathrm{bError}(M,F)\).
* `VDStars` proves the sign reversal \(r=-\ell\) over integer indices.
  On the support of the rescaled window every primal term is strictly
  inside \((a,b)\). For a nonzero dual term the same is true of its
  stationary point, hence its slope is strictly inside the derivative
  interval. Both endpoint half weights disappear in exact finite sum
  bijections after zero terms are removed. The identity
  \(X(-\ell)^2\ell=Y\) forces
  \(F/(128M)\le\ell\le128F/M\), exactly the range used in `dual`.
* `VDStationary` proves the phase \(2\sqrt{Y\ell}+1/8\) and the amplitude
  factorization \(1/\sqrt{f''(X)}=\sqrt{M/(2\ell)}\sqrt{X/M}\).
  This identifies every surviving term with `leading`.
* `VDC` combines the lemmas with the uniform constant \(1+3000 C(K) U\).

This route proves the precise bound used by the Lean argument. It replaces
the manuscript's local stationary-phase derivation with a general transform
whose explicit error is carried by `bError`. The [block estimate](off.md) accounts for each term of this error.

## Serial reproduction

Run from the SquareRoot project, with the pinned dependencies.

```sh
./run --build SqrtBound/Defs.lean
./run --build SqrtBound/MaskDefs.lean
./run --build SqrtBound/BlockDefs.lean
./run --build SqrtBound/Wave.lean
./run --build SqrtBound/TransformDefs.lean
./run --build SqrtBound/VDInput.lean
./run --build SqrtBound/VDGeometry.lean
./run --build SqrtBound/VDDerivatives.lean
./run --build SqrtBound/VDError.lean
./run --build SqrtBound/VDStars.lean
./run --build SqrtBound/VDStationary.lean
./run --build SqrtBound/VDC.lean
./run test/vdcprobe.lean
./run test/vdc.lean
```

Both test files passed. The derived transform and every printed
intermediate lemma depend only on `propext`, `Classical.choice`,
and `Quot.sound`. The Vandehey premise remains an explicit parameter
of the derived transform.
