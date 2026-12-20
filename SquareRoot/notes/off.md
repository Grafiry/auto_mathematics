# Uniform estimate for a positive-difference block

The theorem `RootSieve.offBound_of_meanBound` has type
`ReciprocalBound → AmplitudeBound → MeanBound → OffBound`.
These are interfaces for internal steps of the square-root paper.
The amplitude input is already discharged by `RootSieve.amplitudeBound`.
The audit also composes this implication with the earlier reduction
and verifies the type `ReciprocalBound → MeanBound → SBound`.

## Main term

Write $P$ for the amplitude constant, $R$ for the transform constant,
and $Z=MN^2T^{-\eta/4}$. The exponent coordinates and their admissible
ranges are supplied by the theorem
`RootSieve.exps_exists` in `Frame.lean`.

For $v<0$ the root mean is at most $16C\cdot128L\cdot H_0^2$,
where $H_0=MN/T^{1-\eta}$ and $H=\lfloor H_0\rfloor$.
Indeed the triangle inequality and the total pair count bound every
individual sum by $H^2$. Applying amplitude removal and using $L=F/M$
gives $2048PCH_0^2\sqrt F\le2048PZ$. For $v\ge0$ apply the mean
estimate at the permitted exponent $\eta/4$, followed by amplitude
removal to get $PZ$. The same bound $2048PZ$ therefore covers both
cases, including an empty dual range.

## Transform error

The transform is applied on the exact range from `Frame.num_range`.
For $T\ge2$ one has

$$
  1+\log(2+F)+M/F+F/M^2
  \le 2+\log(2+F)+M/F,
  \qquad 2+\log(2+F)\le(2+3/\eta)T^\eta.
$$

The first part costs at most $16R(2+3/\eta)Z$. Its proof uses the
total multiplicity bound $H^2$ and the exponent inequality
$\mathrm{rough}-f/2\le-18\eta$.
The part $M/F$ is multiplied by the second multiplicity bound
$4K\cdot5W$ per triple. The exponent of $CKW/(FN^2)$ equals
$\kappa-f-j$, which is at most $-1/3-14\eta$.
This contributes at most $16R\cdot20Z$.

Together the main term and error cost at most
$[2048P+16R(22+3/\eta)]Z$. For every fixed $\delta<\eta/4$ the
bracket is eventually bounded by $T^{\eta/4-\delta}$. All constants
are selected before the block indices are quantified.

## Reproduction

Build `MeanDefs`, `MaskMult`, and their pinned dependencies, followed by

```sh
for name in Mass Scale Error Main ''; do
  ./run --build "SqrtBound/Off${name}.lean" || exit 1
done
```

With `Amp` and `Reduce` also built, run `./run test/reduceOffAudit.lean`.
All eleven audited declarations, including the composed reduction, use
only `propext`, `Classical.choice`, and `Quot.sound`.
