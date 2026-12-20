# Summing the charges on the intermediate range

The theorem `Ptwo.Early.summary` takes a valid run, the two
prime-product inputs, the pointwise cost decomposition and bounds on
the nonnegative correction at each touching panel. The conclusion is

$$
  \sum_p C_p \le L V(Z)-\mathrm{reserve}(v)+\mathrm{paid}(v).
$$

The proof uses $t_p=T_p/L$. Since $1/(p t_p)$ is exactly
$L/T_p-L/T_p^+$, the first part telescopes. For the remaining
reciprocal sum, the derivative of
$x-1/x-2\log x$ is $(x-1)^2/x^2$. It gives

$$
  0\le\log(p/(p-1))-1/p\le1/(2p(p-1)).
$$

The upper discrepancy sums to at most $1/(2(Z-1))$ by packing the
disjoint unit intervals ending at the marked primes. The endpoint
bounds from `Early.Valid` then give the specified reserve.

The nonnegative correction is paid on the full log cell since its
length is at least $1/p$. The same elementary log inequality bounds
the width of a mesh interval in log coordinates by the rational
trapezoid expression in `Calc.weight`. Every term of the integer
sum is nonnegative. A total below the failure sentinel forces every
panel to use its actual computed price. Thus the sum of the directed
upper charges is at most `Early.paid`.

Build `Ptwo.EarlyBands` and `Ptwo.SmallMarksTotal` first, then run

```sh
for name in Defs Log Main ''; do
  ./run --build "Ptwo/EarlySum${name}.lean" || exit 1
done
./run test/chargeEarlyAudit.lean
```

All thirteen audited declarations depend only on `propext`,
`Classical.choice`, and `Quot.sound`. No evaluated large-batch module
is needed to build the summation theorem.
