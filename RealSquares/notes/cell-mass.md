# Deterministic construction of the smaller measure

The theorem `Ptwo.CellMass.measure_of_shift` takes the Dickman profile
identity, the upper logarithmic shift for odd primes, the scalar
two-copy capacity comparison, and the radius inequalities. It returns
a finite positive measure on admissible squarefree indices, with the
pointwise domination, total and marginals in `CellMass.Enclosure`.
The theorem `measure` specializes the shift to the two prime-product
inputs in `Product.lean`. The bilinear variant `bilinear_measure`
proves its own capacity comparison and permits thinning factor one.

## Single-cell identity

Put $A=T_p$ and $B=T_p^+=Ap/(p-1)$. The common profile satisfies
$F(t,r)=t j(r/t)$ and
$\partial_t F(t,r)=F(t,r-t)/t$ for $t>0$. Therefore

$$
  F(B,r)-F(A,r)=\int_A^B j((r-s)/s)\,ds.
$$

The integrand is nonincreasing. For $r\le0$ it vanishes. For positive
$r$ use the monotonicity of $j$ and of $r/s-1$ in opposite directions.
Consequently

$$
 F(B,r-B)\le p[F(B,r)-F(A,r)]\le
 \frac p{p-1}F(B,r-A).
$$

The lower bound in this display has coefficient one.
This is the source of the improved joint lower bound.

## Finite extension and occupied labels

Given a continuous function $f$ of the remaining budget define

$$
 E_0(t,r)=f(r),\qquad E_{n+1}(t,r)=
 f(r)+\int_A^t E_n(s,r-s)\frac{ds}{s}.
$$

The Lean definition `gain n A f t r` equals $E_n(t,r)-f(r)$.
The denominator is clamped to $\max(A,s)$ outside the integration
interval so that joint continuity holds globally. The operator
$E_n-f$ is positive, linear and depends only on arguments at most
$r-A$. If $f(u)\le C$ there, then $E_n(B,r)-f(r)\le(B-A)C/A$.

For every $k\ge0$ and $r\le nA$, applying the recurrence to
$f(u)=F(A,u-k)$ gives $E_n(B,r)=F(B,r-k)$ exactly. This follows
by induction from the single-cell identity and the zero profile on
nonpositive arguments. Each nested integral consumes at least $A$
units of budget. There is no limiting process and no truncation error.

Start with odd label $d=1$ carrying $F(T_3,r)$. At each odd prime keep
$f_d(r)$ at $d$ and place $E_n(B,r)-f_d(r)$ at $pd$. The two supports
are disjoint, with all new indices squarefree. For labels coprime to
$p$ their marginals evolve by $E_n$. Marginals containing $p$ evolve
by $p(E_n-f)$ applied to the earlier marginal. Linearity and positivity
propagate the bounds for all smaller budgets. The new single marginal
uses the displayed cell inequality. The new joint lower bound applies
its lower inequality to the previous single lower bound. This gives
the factor one, uniformly for all distinct odd prime labels.

The odd mass at $d$ is bounded by
$F(T_3,r-\log(d)/\lambda)/\varphi(d)$. The induction uses
$\log p/\lambda\le A$, the upper bound for $E_n-f$,
$(B-A)/A=1/(p-1)$ and $\varphi(pd)=(p-1)\varphi(d)$.

## Allocation of the prime two

The support for the returned measure consists of the positive-mass
indices among $d$ and $2d$ for the odd labels. Put the smaller of the
thinned mass and the available quota at $d$ and the remainder at
$2d$. The scalar comparison in `Capacity` ensures the latter does
not exceed its own quota. All odd-divisor marginals are preserved.
The index one receives positive mass. For $c=0$ the elementary bounds
$F(T_3,v)\le v$ for nonnegative $v$ and $F(T_3,v)\le2$ imply the
comparison.

This construction proves the required measure estimates directly from
the profile. No Poisson process, independence, or Laplace-transform
identity is an added input. The actual profile and the local scalar
capacity inequality are obligations in the assembled theorem.

## Sharper upper marginal

The additional theorem `measure_refined` supplies the same simultaneous
bounds and a stronger upper estimate. Preserve $F(A,r-A)$ on the
right side of the cell inequality. The lower inequality applied at
$r-A$ gives
$F(B,r-A)-F(A,r-A)\ge F(B,r-A-B)/p$. Combining these bounds and
propagating the positive linear extension gives

$$
 J_q/\beta\le F(T,r-A)+
 \frac{F(T,r-A)-F(T,r-A-B)}{q-1}.
$$

The one-sided 1-Lipschitz bound in the budget follows from monotonicity
in the time coordinate and $F(t,u)\le u$ for positive $u$. It reduces
the last error to $B/(q-1)$. The same enclosure gives
$J_q\le G$. At the cell where q first enters, decrease of $F(T,r)/T$
as T increases bounds the gained mass times q by the full mass.
The later positive transfers preserve this bound.

## Reproduction

Build `DickmanDefs`, `Product`, and `GramDefs` with their pinned
dependencies, then run

```sh
for name in Defs Profile Gain Flow Copy State Marginal Odd Capacity Pack '' Sharp Refined; do
  ./run --build "Ptwo/CellMass${name}.lean" || exit 1
done
./run test/chargeCellMassAudit.lean
```

All twenty-four audited declarations depend only on `propext`,
`Classical.choice`, and `Quot.sound`.
