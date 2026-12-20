# Ordered prime factors, square terms and the quantitative count

The main theorem of this step is
`Ptwo.Charge.quantitative_of_total`. Given the weighted mass estimate
in `Ptwo.MassBound`, a valid plan for a panel with
$14\le L\le\ell\le L+3/8$, and the strict margin
$0.005<\ell-\mathrm{total}$, it concludes
$H/(210L)<\#\mathrm{hits}$. These are internal inputs to be discharged
in the final assembly.

## Exact interfaces

`ChargeDefs` defines the sets of marks and repeated marks, the
small-prime predicate, and the two families of supports and
coefficients. A mark set may include whole groups straddling a cutoff.
The validity conditions only use the consequence of group order that
a prime occurring in a supported index for $p$ is strictly below $p$.
The singleton test is required only at primes dividing some supported
index. The normalized cost in `total` includes the explicit
large-square upper bound.

## Proof

* `ChargeFactors` takes the first three entries of the sorted list of
  prime factors with repetitions, proves their product divides $m$,
  and bounds their logarithmic sum by $2\ell$.
* `ChargeSingle` evaluates a divisor sum having no earlier prime in
  its cofactor as its base. With at most one earlier prime, the only
  other possibility is the exact singleton test from `Defs`.
* `ChargePointwise` proves the charge bound for every integer with at
  least three prime factors. Repetition of the first prime is handled
  by the additional square. If the logarithmic sum of the first two
  exceeds $\ell$, the second prime exceeds every support radius.
  It cannot repeat outside the large-square correction. The third
  square only needs the same singleton test as the second.
* `ChargeTailSmall` counts multiples by their distinct quotients and
  telescopes $1/p^2\le1/(p-1)-1/p$, starting at $\lceil Z\rceil$.
  `ChargeTail` handles larger prime squares by fixing the cofactor.
  The strict endpoints exclude two possible integer roots even for
  cofactor one. The normalized bound is
  $\ell(2/(Z-1)+2\exp(2\ell/3)/H)$.
* `ChargeCount` expands the weighted sums on the finite open band and
  bounds good integers by their indicator. `Charge` proves $L\le H$
  and $H\ge100$ for $L\ge14$ using elementary exponential estimates.
  These bounds imply
  $\ell(1/(210L)+0.2/H^3)\le0.005$ by exact rational arithmetic.

## Reproduction

After building `Ptwo.Defs` in the pinned project, run

```sh
for name in Defs Factors Single Pointwise TailSmall Tail Count ''; do
  ./run --build "Ptwo/Charge${name}.lean" || exit 1
done
./run test/chargeAudit.lean
```

The audit displays the full definitions and verifies the expected
conclusion. All twelve audited declarations depend only on
`propext`, `Classical.choice`, and `Quot.sound`.
