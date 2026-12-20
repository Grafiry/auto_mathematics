# High marked primes

`Ptwo.High.results` takes the same three explicit literature parameters
as [the one-parameter price estimate](full-price.md), namely
`Rosser23`, `AxlerProduct`, and `Full.RamareAkhilesh`. It proves
`High.Result s` for every row of `High.scenes`. The table has 72 closed
parameter cells grouped into 19 groups. Combining these bounds with low
and repeated-prime terms, and covering \(x,Z\) by actual cells, are
separate obligations in the whole-paper proof.

## Meaning of a row

For a row \((l,h,a,b,p,C)\), all entries are natural numbers.
`High.Applies` means \(x\ge1\), \(L=\log(x+1)\ge21.75\),
\(10^6/L\in[l,h]\), \(10^6T(Z)/L\in[a,b]\), and \(Z\ge p\ge37\).
The row with \(l=0\) has no upper cutoff on \(L\). The integer \(p\)
is an ordinary lower bound on the cutoff. A row supplies actual
coefficient functions for all primes in
\([\exp(0.35L),x+1)\) with total charge at most \(C/10^6\).
`High.Permit` gives the support, nonnegativity, head, and singleton
conditions. In particular the support lies strictly below
\(\exp(L/2)\) and all its prime divisors are strictly earlier than
the marked prime.

## Prime blocks and the two prices

The marks are split by the integer part of
\((\log p-0.35L)/0.68\). A complete slot has lower log endpoint
\(u\) and contains exactly the primes in
\([\exp u,\exp(u+0.68))\). A partial final slot uses local weights.
The local log-radius is \((L-\log p)/2+0.346\).
A common square may be used on a full slot with \(u\ge100\)
and log-radius \(r\ge19\).

The two endpoint comparisons for the normalized Mertens product give
\[
  \frac{0.65}{u+1}\le\sum_{p\text{ in slot}}\frac1p\le\frac{0.7}{u}.
\]
The first inequality follows from
\(1-\prod(1-1/p)\le\sum1/p\). The second uses
\(1+\sum1/p\le\prod p/(p-1)\). Thus the prime count is at most
\(1.5\exp(u)/u\). In the full block this halves the factor in
the squared Cauchy bound in [the bilinear estimate](bil.md).
Consequently an error budget of \(2(0.13/(u+1))^2\) suffices to charge
each block at the single-vector objective with power \(1/2\) and
penalty 0.2. `HighScale` proves an explicit sufficient gain

\[
 2r\le L-u+\min\left(
 \frac{u-L/2-18.52-\log u}{2},\;
 \frac{u/2-18.52-\log u}{3},\;
 \max_{(b,c)}\frac{(1-b)(L-u)-c-9.08-\log u}{1+b}
 \right),
\]
where \((b,c)\) runs over the three affine majorants for \(\log K\)
in `BilK.lean`. The allowance for the difference between \(\log H\)
and \(L\) is explicitly verified. The constants include a gain of 0.69
in each exponent, permitted by \(\exp(0.69)<2\).

Each square is chosen with the exact minimizer supplied by
`Gram.exact_duality`. This choice precedes all price comparisons, so
different enclosing cells can certify upper bounds through different
feasible test vectors. Every marked prime in a common slot still uses
the very same minimizing vector. `HighAssemble` bounds the total
charge by the sum of the corresponding minimum objectives divided
by the prime.

## Verified outer calculation

* `HighCells` places all scaled Mertens cells in
  \([0.349995,1.00001]\). `HighDrift` controls the difference between
  an arbitrary cell point and \(\log p/L\), with finer bounds for
  larger primes.
* `HighCalc` implements nonnegative integer arithmetic at scale
  \(10^{10}\). `HighPolicy` and `HighSchedule` select one common
  radius for the slot by rounding the normalized lower log endpoint.
  They round the increasing affine branches and decreasing affine
  branches in opposite directions. A slot used this way has
  \(u/L\le1-36h_1\), where \(h_1\) is the cell's upper bound for
  \(1/L\). One of 5, 6 or 7 is chosen so that
  \(1-36h_1\le h_1\exp(D)\). The elementary logarithm inequality
  gives \((c+\log u)/L\le(c+D)h_1\) for positive offsets \(c\).
  A reversed pair of mode thresholds disables common slots.
* `HighEnclosure` encloses the normalized gap \(Y=y/L\) and extra
  log-level \(G=(2r-y)/L\) in every coarse and fine outer interval.
  Both potential prices are tested when a cell can meet a switching
  point. The larger certified price then suffices.
* `HighCV`, `HighHead`, `HighShift`, and `HighRoot` verify every
  component of the inner price rectangle. The elementary head is
  \(2Y/(Y+G+2c_v/L)\). Its bound uses the same endpoint for both
  occurrences of \(Y\). The constraint-free shortcut is used only
  when the active case has been excluded. In particular the upper
  support coordinate retains the extra term \(T(Z)/(Z-1)\) and
  the prime-product error.
* `HighPrice` applies `FullPrice.certified` and `empty_price`.
  One coarse enclosure supplies the nonnegative correction to every
  fine subinterval. The main term is bounded afresh on each fine
  subinterval. `HighGrid` proves that the closed fine intervals cover
  every real point, reorganizes the two loops exactly, and rounds every
  term upwards before applying `Pack.panels`.
* The 19 `HighBatch` files contain the individual candidate meshes and
  their kernel proofs. The resulting computed bounds are checked
  against the ceilings of `HighData`. The supplied mesh counts cover
  127616 fine outer cells and 287792 active inner cells in the Python
  mirror. The proof does not rely on these diagnostic counts. The
  actual executable check includes each inner row condition as well
  as the total price.

## Serial reproduction

Build the common `Defs`, `Cells`, `Product`, `Gram`, `FullSupport`,
`PackPrime`, and `Fixed` modules, and the local and bilinear modules
listed in the linked notes. The order below avoids a dependency cycle
between the high-mark declarations and the general price theorem.

```sh
for f in HighGroup HighSharp HighScale HighDefs HighBlocks HighAssemble HighCells
do
  ./run --build "Ptwo/$f.lean" || exit 1
done
```

Build the remaining dependencies of `Ptwo.FullPrice` as specified in
[full-price.md](full-price.md). Then run

```sh
for f in HighScene HighCalc HighData HighPolicy HighSchedule HighDrift HighEnclosure \
         HighCV HighHead HighShift HighRoot HighPrice HighGrid
do
  ./run --build "Ptwo/$f.lean" || exit 1
done
for f in Ptwo/HighBatch*.lean
do
  ./run --build "$f" || exit 1
done
./run --build Ptwo/HighCert.lean
./run --build Ptwo/High.lean
./run test/high.lean
```

No Python process is needed to recheck a certificate. The optional
diagnostic mirror is `research/high_checker.py`. The search and
serialization scripts `high_witness.py` and `high_generate.py` use only
the standard Python library and the given `high-scenes.csv`. They
regenerate `high-witness.csv`, `HighData`, the 19 batches, and
`HighCert`. Their numerical predictions are untrusted. Each candidate
uses a separate `decide +kernel` proof checked in Lean.

The 72 individual kernel proofs and the aggregate theorem have passed.
The test `test/high.lean` prints the three literature statements and checks
the table length, theorem types and axioms. `High.checked` uses only
`propext` and `Quot.sound`. The real-valued theorem `High.results` uses
only `propext`, `Classical.choice` and `Quot.sound`, with the three
literature statements as explicit arguments.
