# Extended small-prime budgets and the product cutoff

## Small primes

`Ptwo.SmallWide.group` produces a strategy on all primes below the
real cutoff Z. It takes the two previously recorded prime-product
inputs, the Dickman function input, the log range, the upper bound
on $T(Z)/L$ and the scalar certificate. The ordinary local estimate is
a proved module, invoked internally.

For an odd prime p use the deterministic cell construction with

$$
 r=\frac{L-\lambda T_p+1.19}{2\lambda},\qquad
 R=\exp(\lambda r),\qquad c=3,\quad\beta=0.999999.
$$

The radius is admissible because $R^2\le3.33H/p$ and $R\ge e^3$.
The local quadratic estimate is thus available with coefficient 3.
At p = 3 the radius may exceed the global threshold for the support.
Every supported squarefree integer in this case divides 2, so the
threshold still holds strictly. Prime two is treated on its singleton
support with excess at most $10^{-9}$.

For the odd primes the excess over $LV(p)/p$ is bounded by

$$
 \left(\frac{L}{T_p}-\frac{L}{T_p^+}\right)
 \left(\frac1{\beta j(r/T_p)}-e^{-\gamma}\right).
$$

The intervals $[-L/T_p,-L/T_p^+]$ are disjoint except at endpoints.
The checker uses 256 uniform subintervals in $L/T$ up to 20. The
profile bound at 9 controls the rest up to 136. The extra budget
outside the mesh, including p = 2, is at most 0.0001. The later
parameter rows use the direct exponential-moment strategy.

The first eleven excess bounds in millionths are
29000, 29000, 18500, 15500, 4500, 800, 150, 110, 110, 110, 110.
The last eight are 30. The exact log ceilings and product cutoffs are
part of the theorem types in `SmallWideVerified.lean`.

## Selecting Z

`Ptwo.Choose.exists_valid` chooses the least integer Z at which
$T(Z)\ge aL$. The test verifies $T(p_{\min})<aL$ using the directed
exponential estimate and an outward square-root bound. The preceding
integer is therefore at least $p_{\min}$. The jump factor is at most
$p_{\min}/(p_{\min}-1)$, which is included in the certified upper
bound. The crossing occurs by the ceiling of half the allowed upper
cutoff. This leaves the chosen integer inside the required real range.

The nineteen scalar tests in `ChooseVerified.lean` are independent
of the full earlier-prime panel computations. The latter enter via
the explicit final premise of `exists_valid`. Changing the number of
panels to any positive value leaves the scalar conditions unchanged.

## Reproduction

Build the existing local, small-mark, product, capacity, Dickman,
fixed-point and packing modules, followed by

```sh
for name in Local Weights Calc Verified Grid Pack ''; do
  ./run --build "Ptwo/SmallWide${name}.lean" || exit 1
done
```

After `Ptwo.EarlyNumeric` run

```sh
for name in Calc Verified Crossing ''; do
  ./run --build "Ptwo/Choose${name}.lean" || exit 1
done
./run test/chargeWideAudit.lean
```

The 54 inspected declarations use only `propext`, `Classical.choice`,
and `Quot.sound`. The nineteen small-prime budget checks use
`propext` only. The nineteen scalar cutoff checks have no axioms.
