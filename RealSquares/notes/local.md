# Local square bounds and the finite row certificate

The two outputs are `Ptwo.localBound : LocalBound` and
`Ptwo.localTight : LocalTight`. The latter is the near-cutoff variant
with \(R^2\le H/a\) and the quadratic penalty \(0.128(d/R)^2\).
Both are fully proved without an external parameter.

## Common arithmetic expansion

Write \(g=(d,f)\), \(v=d/g\), \(w=f/g\). Every divisor \(r\mid g\)
contributes a basis function at denominator \(k=vwr\).
The coefficient is the sign \((-1)^{\omega(r)}\) times
\(m(g,r)=\varphi(g/r)\prod_{p\mid r}(p-2)\). This follows by multiplying
the one-prime identity \(D_p^2=(p-1)-(p-2)D_p\), where \(D_p\) is
the signed Ramanujan basis. `LocalProduct` proves the expansion using
squarefree multiplicative convolution. `LocalMoments` derives

\[
 \sum_r k m(g,r)\le df,\qquad
 \sum_r\varphi(k)m(g,r)=\varphi(d)\varphi(f).
\]

For the local estimate the relevant moment uses
\(k^3\prod_{p\mid k}(1-p^{-3})\). A prime shared by both denominators
contributes \((p-2)(p^3-1)+p-1\le(p-1)p^3\). With the weight
\(d/f\) in the elementary two-variable square inequality, the remaining
row sum is bounded by \(T_d(\lfloor R\rfloor)\), where

\[
 T_d(M)=\sum_{1\le f\le M} f^2
 \prod_{p\mid d}
 \begin{cases}p^{-2}&p\mid f,\\1+p^{-1}+p^{-2}&p\nmid f.\end{cases}
\]

The sum includes all positive integers up to \(M\). Thus enumerating
squarefree \(f\) is unnecessary. `LocalMatrix` implements the zero-mode
identity, the symmetric square inequality, and the passage to the cost.

## Recurrence and rigorous certificate

`LocalRows` proves for \(p\nmid d\) the exact recurrence

\[
 T_{pd}(M)=(1+1/p+1/p^2)T_d(M)-p(p+1)T_d(\lfloor M/p\rfloor).
\]

The local multiplier has mean one. For every real \(t\ge0\), induction
from the sum of squares yields

\[
 |T_d(\lfloor t\rfloor)-t^3/3|\le (2/3)t^2G(d),\qquad
 G(d)=\prod_{p\mid d}(2+2/p+1/p^2).
\]

`LocalGrowth` proves \(G(d)^3\le9^3 d\) by isolating 2, 3, 5 and 7.
For \(M\ge8000\) and \(d\le M\) this gives \(T_d(M)\le0.35M^3\).
For \(400G(d)\le49M\) it gives \(T_d(M)\le0.415M^3\).
Any prime factor of \(d\) at least 29 already implies this second
condition for every \(M\ge d\).

`LocalCheck` covers all remaining cases in the Lean kernel. The nine
primes below 29 give 512 subsets. For each subset, its product is
\(d\). The only values checked range from \(d\) through
\(\lfloor400G(d)/49\rfloor\). `num_spec` proves the integer numerator
equals \(6d^2T_d(M)\), including the nonnegativity needed for truncated
natural subtraction. `mag_spec` proves the integer magnitude equals
\(d^2G(d)\). The checker tests the normalized bounds 1 for \(M<20\)
and 0.415 otherwise. `verified` uses `decide +kernel` and its axiom list
is empty. `select`, `checked_list` and `checked_bound` prove that this
Boolean computation covers the required mathematical assertions.

Finally `Local` converts the integer thresholds to the real breakpoints
at \(e^3,e^{10}\). Multiplication by the Fourier and zeta bounds yields
the three stated cubic penalties. The stronger Fourier coefficient
\(1/(6\pi)\) and the bound \(T_d(M)\le M^3\) give the near-cutoff
variant, using \((d/R)^3\le(d/R)^2\).

## Build and verification

After the modules listed in [the preceding section](trig.md), run

```sh
./run --build Ptwo/BilDefs.lean
./run --build Ptwo/LocalProduct.lean
./run --build Ptwo/LocalMoments.lean
./run --build Ptwo/LocalRows.lean
./run --build Ptwo/LocalGrowth.lean
./run --build Ptwo/LocalCheck.lean
./run --build Ptwo/LocalMatrix.lean
./run --build Ptwo/Local.lean
./run test/local.lean
```

The test passed. Both top-level outputs use only `propext`,
`Classical.choice` and `Quot.sound`. The finite Boolean certificate
uses no axioms.
