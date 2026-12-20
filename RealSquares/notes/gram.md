# Quadratic minimization and the two finite certificates

## Exact optimization

`Ptwo.Gram.exact_duality` provides both the minimizing vector and
maximizing multiplier, equality of their objective values and the
global extremal properties. The inputs are a finite support containing
one, positive weights on the support, a finite set of prime constraints
and a nonnegative base A. The support need not contain every
constrained prime.

The proof uses $v_q(d)=J_q/G-q\mathbf1_{q\mid d}$ in the weighted
pairing with mass $g_d$. For nonnegative multipliers $a_q$, the
coordinate $d=1$ alone contributes
$g_1(\sum J_q a_q/G)^2$ to the quadratic penalty. The linear term
before doubling is at most $A\sum J_q a_q/G$. A compact box therefore
contains a maximizer. Setting zero-mass coordinates to zero never
decreases the dual. Exact quadratic identities for increasing one
coordinate and contracting the whole vector give feasibility and
equality. This also works with redundant constraints.

`GramNormalized` rewrites $\alpha_q=J_q a_q$ on the active set and
recovers the formula of the manuscript with ordered off-diagonal
pairs. `Gram.construct` gives admissible coefficients from any uniform
dual bound. The empty constraint case is `Gram.unconstrained`.

## Envelopes and split masses

`GramEnvelope` uses $x_q=J_q a_q$ and bounds the dual by
$2D^t x-\sum x_q^2/t_q+x^t Cx$. The comparisons in `Envelope`
contain no division by $J_q$. They remain meaningful for missing
prime factors. `GramTransport` and `GramSplit` send each coordinate
through a nonnegative matrix $w_{qi}$ with row sums one. A positive
local allowance $r_{qi}$ is needed wherever $w_{qi}>0$. Its bin
budget satisfies $\sum_q w_{qi}r_{qi}\le t_i$. Completing squares
gives the weighted Cauchy inequality for each bin. The diagonal
comparison uses the averaged self-interaction. A deterministic bin
assignment is the special case `Gram.assign`.

## Finite matrix checks

For a symmetric nonnegative matrix the weighted row inequality follows
from the two-variable square $(x_i u_j-x_j u_i)^2\ge0$.

* With positive $u$, $D\ge0$ and $D+Cu\le u/t$, the form is bounded
  by $D^tu$. For $u=t(D+z)$ this is $\sum t_iD_i^2+d^tz$ on coarse
  groups. `GramSuper` also permits zero entries, via an arbitrarily
  small perturbation of the weighted test vector. A one-sided residual
  at most $\epsilon h$ yields the certified upper vector
  $z+\epsilon h/(1-\eta)$.
* Put $D'=C(tD)$. The exact shift $x'=x-tD$ removes
  $\sum t_iD_i^2+(tD)^tD'$ and leaves the same form in $(D',x')$.
  Three shifts, then the weighted row estimate, give the six-term
  formula with the final even term multiplied by $1/(1-\eta)$.
  `Ptwo.Gram.coarseSix` in `GramCoarse.lean` displays the
  evaluation by three products with the coarse matrix. The equality
  to the ungrouped bound is `coarse_identity`.

The input comparisons, group capacities and row tests are obligations
for the numerical part. These modules prove the implication to a
feasible sieve vector once the bounds are supplied.

## Reproduction

Build `Ptwo.Defs`, then run

```sh
for name in Defs Basic Weak Compact KKT Entries '' Normalized Form Envelope Neumann Super Transport Split Group Coarse; do
  ./run --build "Ptwo/Gram${name}.lean" || exit 1
done
./run test/chargeGramAudit.lean
```

The audit prints the exact definitions and main interfaces. All
seventeen checked declarations use only `propext`, `Classical.choice`
and `Quot.sound`.
