# Deterministic small-prime strategy

The public theorems are `Ptwo.SmallMarks.wide` and
`Ptwo.SmallMarks.large`. Both take the internal local estimate
`LocalBound` and the two published product inequalities `Rosser23`
and `AxlerProduct` used in the common product module. The auxiliary
theorem `generic` takes only the shift consequence for odd primes
and a verified logarithmic budget.

For $x\ge1$, $Z\ge3$, they produce finite supports and coefficient
functions for all primes below the real cutoff. Every support is
squarefree, has only earlier primes, and lies strictly below
$\exp(L/2)$. The base is nonnegative with square exactly $L$.
The certified excess above $L(1-V(Z))$ is at most

* $0.00003$ if $L\ge21.75$ and $T(Z)\le0.05 L$.
* $10^{-8}$ if $L\ge600$ and $T(Z)\le0.0300004 L$.

## Proof

Generate the earlier squarefree products by adjoining one prime at a
time. The unweighted reciprocal-totient mass is exactly $e^\gamma T_p$.
With $t=2/(\lambda U)$ and $U\ge T_p$, the relative multiplier at
an earlier odd prime q is

$$
  1+(\exp(t\log q)-1)/q\le
  \exp(6.4(T_q^+-T_q)/U).
$$

The proof uses the exponential chord on $[0,2]$, the upper logarithmic
shift, and $T_q/q\le T_q^+-T_q$. Prime two contributes at most
$\exp(t\log2)$. Thus the full moment at $U=T_p$ is at most
$e^\gamma T_p\exp(t\log2+6.4)$.

Choose $R^2=2H/p$. Both ranges give $\log R\ge10$. The combined
loss of truncation and the local norm multiplier is bounded by
$(d/R)^t$ since $0<t\le3$. Consequently the available mass is at
least $e^\gamma T_p(1-\varepsilon_p)$ for
$\varepsilon_p=\exp(6.4-aL/T_p)$, with $a=0.88$ or $0.96$
respectively. The exact unconditioned Gram optimizer gives the local
cost $L V(p)/p$ times at most $1+2\varepsilon_p$.

The main terms telescope. For the excess use
$\exp(v)\ge1+v$ at $v=aL(1/T_p-1/T_p^+)$.
This telescopes the excess to at most
$2\exp(6.4-aL/T(Z))/(a e^\gamma)$. The separate excess at prime two
is at most $10^{-9}$. The final constants use rational powers of
$2.71$ checked by the kernel.

## Reproduction

Build `CellMassCapacity`, `Gram` and their dependencies first.

```sh
for name in Defs Jump Products Loss Radius Weights Two Total ''; do
  ./run --build "Ptwo/SmallMarks${name}.lean" || exit 1
done
./run test/chargeSmallAudit.lean
```

All fifteen dependency checks in the audit report only `propext`,
`Classical.choice`, and `Quot.sound`.
