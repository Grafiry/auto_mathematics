# Section 4 of the square-root interval paper

The theorem `RootSieve.sBound_of_offBound : OffBound → SBound` proves
the complete reduction to positive differences. The sole premise is the
internal block estimate from later sections. It must be discharged in
the assembled proof. No analytic estimate from the paper is treated as
an external theorem in this reduction.

## Finite reduction

* `ReduceCauchy` constructs a smooth bump centered at $3/2$, with
  inner radius $1/2$ and outer radius $1$. It is one on $[1,2]$ and
  takes values in $[0,1]$. The proof gives $|S|^2\le M U$ and expands
  the nonnegative square exactly, retaining both oscillatory factors
  inside the sum over $m$.
* `ReduceSigns` conjugates the negative half by interchanging the two
  denominator coordinates and the two numerator coordinates. For the
  diagonal, hold $n_1,h_2$ fixed. Since $h_1 n_2=h_2 n_1$, mapping a
  solution to $h_1$ injects it into the divisors of $h_2 n_1$. Under
  the proved uniform divisor estimate with budget $Y$, the number of
  zero differences is at most $NHY$.
* `ReduceDyadic` chooses the base $2^{\lfloor\log_2(\min(n,R))\rfloor}$
  for a positive index $n$. Each base divides the largest power of two
  at most $R$, so at most $Y$ bases occur. For $1\le n\le2R+1$ the
  interval $[D,4D)$ covers all indices assigned to base $D$. For
  $n\le R$ the usual half-open boxes $[D,2D)$ are exact.
* `ReduceTriple` maps $(n_1,n_2)$ to $(d,r,s)$ using their gcd.
  Its explicit left inverse recovers both denominators. On a fixed
  block $D$, each positive difference is at most
  $2\lfloor HN/D\rfloor+1$. The fiber at $k$ has cardinality
  $\mathrm{mult}(H,r,s,k)$ and the phase on that fiber yields the
  exact sum $B$ with denominator $drs$.
* `ReduceOff` groups these differences using the same dyadic
  construction at $R=\lfloor HN/D\rfloor$. Each block retains the
  original sum over $k$ inside the absolute value. With the finite
  block bound $V$ and $2NH\le T^8$, the result is
  $|S|^2\le M(3MNHY+2Y^2V)$.

## Exponents and endpoints

For $0<\delta<\eta/8$, set $\varepsilon=(\eta/4-2\delta)/4$
and $\xi=2\delta+3\varepsilon$. Then $0<\xi<\eta/4$ and
$H=\lfloor MN/T^{1-\eta}\rfloor\le NT^{-\xi}$.
The module `Reduce` applies the block estimate with exponent $\xi$,
the uniform divisor estimate with $Y=T^\varepsilon$, and the eventual
inequality $Y\ge5$. This yields the exact coefficient one in
$|S|\le MNT^{-\delta}$. Both endpoints of the $x$ range in
`BlockDefs` are passed through unchanged.

## Reproduction

Use the pinned project environment. The prior modules needed are
`BlockDefs`, `Wave`, `Exponents`, and `Divisors` with their dependencies.

```sh
for name in Dyadic Cauchy Signs Triple Off ''; do
  ./run --build "SqrtBound/Reduce${name}.lean" || exit 1
done
./run test/reduceAudit.lean
```

The audit prints both definitions and checks the exact implication.
All eleven inspected declarations depend only on `propext`,
`Classical.choice`, and `Quot.sound`.
