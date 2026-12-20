# Final large-height assembly

`Ptwo.Finish.large` concludes `Ptwo.Large`, the strict quantitative bound
for all real \(x\ge1\) with \(L=\log(x+1)\ge21.75\). The result is a
reduction, with four explicit parameters for the established analytic
inputs and two internal project obligations. The external parameters
are `Rosser23`, `AxlerProduct`, `DickmanLaw`, and
`Full.RamareAkhilesh`. The internal obligations are

* `Finish.EarlyImp`, the theorem taking a valid cutoff to the
  intermediate-prime strategy and its cost.
* `Finish.ExactRows`, the conjunction of 19 exact equalities for
  `Early.Calc.sumN (Early.Calc.bill v) v.n` at the specified runs.

The high-prime estimates are already supplied by
[`High.results`](high.md). The small-prime and repeated-prime
estimates are imported as proved theorems. The [middle-prime proof](early.md) supplies the first obligation
and the adapter `FinishExact` supplies the second from the checked
batches. The small-height input is separate from this reduction.

## Coverage and choice of cutoff

`FinishData` records the nineteen rows of [the grouping table](../tools/groups.py).
Every row carries the precise earlier-prime run, its earlier-prime bill,
the small-prime budget, and the high-mark ceiling. The upper log
endpoint is in millionths, with zero indicating no upper endpoint.
`chain` verifies the first lower endpoint and every transition using
integer arithmetic. `select_row` proves that the chain covers each
real logarithm at least 21.75. Shared endpoints can be taken from either
adjacent closed interval.

`Choose.exists_valid` supplies one cutoff per real argument. The same
cutoff is used in all the strategies. For the high table a row is
compatible only if the full interval for \(T(Z)/L\) fits, the minimum
cutoff is satisfied, and the high ceiling is no larger than the row
allowance. Starting from an upward rounding of the largest possible
\(10^6/L\), `walk` decreases its frontier only through a compatible
closed interval that contains the old frontier. `highOK` requires
strict progress and coverage of the lower end, including the case zero
on the unbounded row. The induction in `walk_cover` then returns an
actual covering scene for any real reciprocal log-height. No sampled
parameter values are used for this implication.

## Income and costs

At the working scale \(10^{10}\), `FinishIncome` proves the income
lower bound for every valid row. For a nonnegative candidate \(t\),
sixteen successive downward-rounded squarings start with a lower
bound on \((1-t/65536)_+\). This value is at most
\(\exp(-t/65536)\), so the result is at most \(\exp(-t)\).
The integer test for the lower logarithm witness forces

\[
 a_{\max}\le 0.34999\exp(-t),
 \qquad t\le\log(0.34999/a_{\max}).
\]

Here \(a_{\max}\) is the normalized upper endpoint of \(T(Z)/L\).
The proof uses the explicit lower bound on \(e^{-\gamma}\) from the
project's Euler-constant calculation and rounds the reciprocal
subtraction upward. The integer debit charges 0.005, both upper
allowances, the appropriate repeat branch, the large-square tail,
and the exact earlier-prime bill. Monotonicity of \(u\exp(-u/3)\)
for \(u\ge3\) follows directly from \(1+v\le e^v\). Thus the tail may
be evaluated using the row's lower log endpoint. `budget_real`
proves the strict comparison with `Early.reserve`.

The 19 checks of `ready` and the log-interval chain are separately
reduced in the kernel. Their aggregate theorems `allReady` and
`covers` have empty axiom lists. The debit uses the listed integer
bills, and `ExactRows` is required to identify them with the actual
earlier-prime sums. The passed readiness test alone supplies no such
identification.

## One simultaneous charge plan

`FinishPlan` uses the three disjoint mark ranges below \(Z\), from
\(Z\) up to \(\exp(0.35L)\), and from there up to \(x+1\), each with
its left endpoint included when applicable and its right endpoint
excluded. It proves all fields of `Charge.Valid` and the finite sum
identity for the merged strategies. In particular \(L(1-V(Z))\)
from the small primes adds to \(LV(Z)\) from the intermediate
primes. The repeating factors have separate coefficients, and the
remaining tail is the one in the charge lemma. The strict comparison
leaves more than 0.005 and hence yields the quantitative result
through `Charge.quantitative_of_total` and the proved `massBound`.

## Build and scope of the verification

Build the common project modules, including `High`, `EarlyNumeric`,
`Choose`, `SmallWide`, `Repeat`, `Charge`, and `Small`. The following
serial commands reproduce this reduction independently of the long
earlier-prime computations.

```sh
for f in FinishDefs FinishData FinishCover FinishIncome FinishPlan Finish
do
  ./run --build "Ptwo/$f.lean" || exit 1
done
./run test/finish.lean
```

These commands passed. `Finish.large` uses exactly the three standard
principles `propext`, `Classical.choice` and `Quot.sound`, with the explicit
premises listed above. The test prints the statement and intermediate
conditions, and checks the 19-row length.

`FinishExact.lean` is a separate adapter for the proved
`EarlyBatch00` through `EarlyBatch18` equalities. It must be built only
after those files have completed the numerical verification. The
optional generator `research/finish_generate.py` reads the literal
run definitions, displayed targets, small-prime checks, and high
table, and writes `FinishData.lean` and `FinishExact.lean`. All
generator output goes through the mathematical and integer checks.
