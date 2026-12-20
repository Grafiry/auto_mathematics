# High-mark single-parameter prices

The theorem `Ptwo.FullPrice.certified` accepts a full-support regime, a
fixed-point rectangle covering the specified parameters, and the proof
of `check R m = true`. It returns

$$
 \mathrm{High.Priced}\left(Z,r,y,k,c,\frac{y}{r+c_v}
          +\mathrm{value}(\mathrm{correction}(R,m))\right).
$$

The external parameters are `Full.RamareAkhilesh`, `Rosser23`, and
`AxlerProduct`. The first is documented in [the full support
note](full.md). The latter two enter through the open and closed
prime-product estimates in `Product.lean`. The input rectangle and
the evaluation of the checker for each concrete outer panel remain
obligations of the panel calculation.

## Analytic bound

Set $\sigma=r+c_v$ and $\alpha=\sqrt{y/\sigma}$. For each prime
$q\ge Z$ with $q\le e^r$, use its square-root cell

$$
 [\sqrt{T_q/\sigma},\sqrt{T_q^+/\sigma}].
$$

Its right endpoint $h_q$ satisfies $h_q/q\le2$ times the cell width.
The proof bounds $J_q$ above by
$U_q=\sigma(1-h_q^2+a_1)$ and keeps the two-prime lower bound
$V_{qv}=(r-\log q-\log v)_+$. It verifies every condition in
`Row.Data`, including the nonnegative matrix test. Both endpoints of
the real prime products are used with their correct strict or inclusive
conventions. The threshold $Z$ need not be integral.

For a numerical subinterval $[l,u]$ meeting the q-cell, put
$U=1-l^2+a_1$ and $t=1-u^2-a_2$. The row sum is paid by the integral
of $2(1+a_1-z^2)-2(t-z^2)_+/U$ from the common lower bound to one.
The positive term is evaluated from its primitive. The negative term
uses a lower cutoff for $t$ and its square root. The proof of
`Model.load_bound` tracks each directed rounding and implies strict
row feasibility from the positive integer denominator in the checker.

For the drift, $\sqrt{\log q/\sigma}\le1.0000061u$. When $U\le1$,
the branch above the singleton threshold decreases with the head, so
the bound uses both head endpoints. When $U>1$, the upper endpoint
alone suffices. The final sum over primes is converted to a finite
upper sum of cell prices by `Pack.panels`.

## Reproduction

Build `Full`, `Row`, `HighCells`, and their pinned prerequisites.
The integer arithmetic in `Fixed` uses scale $10^{10}$.

```sh
for name in Calc Geometry Matrix Integral Round Load Drift Charge Mesh ''; do
  ./run --build "Ptwo/FullPrice${name}.lean" || exit 1
done
./run test/chargePriceAudit.lean
```

All fourteen audited declarations use only `propext`,
`Classical.choice`, and `Quot.sound`.
