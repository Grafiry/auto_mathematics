# A common square over a block of primes

## Results

The kernel-checked estimates in `Ptwo/Bil.lean` have no external
hypotheses. For the ordinary positive parameters of Section 4 and
a common real coefficient vector they give the original
`bilinearBound : BilinearBound` and the stronger
`bilinearHalfBound : BilinearHalfBound`. The main term uses the full
totient norm in both statements. The strengthened error uses
\[
 Q_{1/2}=\sum_{d\in S}\varphi(d)y_d^2\sqrt{d/R}.
\]
The numerical factors 8 and 100000 in the squared error are preserved.
The assumptions specify \(x\ge1\), \(P>0\), \(\log P\ge100\), \(R\ge1\),
and positive \(K\) satisfying the pointwise denominator inequality
`KBound R K`. Every finite subset of the primes of the closed interval
\([P,2P]\) is allowed. See `BilDefs`, `BilHalfDefs` and `test/bil.lean`
for the exact declarations.

The large-mark application uses the sharper group theorem
`Ptwo.High.sharp_group` and `Ptwo.Bil.full_mean` with the same
half-power norm. The two general statements in `Ptwo/Bil.lean`
also have independent proofs and are tested separately.

## Coefficients and reweighting

`BilEuler` proves the elementary Euler product bound by checking the
primes through 31 directly. The tail at integer \(n\ge32\) is bounded
by \((n-1)^2/((n-2)n)\), which telescopes. `BilDen` groups the signed
coefficients at each denominator using the expansion from
[the local estimate](local.md) before taking absolute values.
`BilCount` and `BilNorm` give the original two moment estimates.

The strengthened first moment in `BilHalfFirst` uses
\(\sum_{d\in S}d/\varphi(d)\le2R\) and the estimate
\(d/R\le\sqrt{d/R}\). For the second moment, set
\(g=(d,f)=rs\), \(d=gv\), \(f=gv'\), \(k=vv'r\). The multiplicity
\(m(g,r)\) is at most \(rs\) and \(df=krs^2\le R^2\).
The weight inserted into Cauchy's inequality is
\(\tau=\sqrt{d/R}\sqrt{f/R}\). Fixing \(k,r,v\), the parameter \(s\)
determines the representation. If \(s_*\) is its maximum in the slice,
there are at most \(s_*\) representations. In `BilHalfCount.slice_cross`
the exact inequality
\[
 (m(g,r)/\tau)\,s_* k\le R^2
\]
is proved by squaring, using \(krs_*^2\le R^2\). The slice costs at most
\(R^2/k\), just as in the original proof. The number of choices of
\(r,v\) is at most \(3^{\omega(k)}\). The other factor of Cauchy's
inequality now carries \(\tau\), and sums with the totient multiplier to
exactly \(Q_{1/2}^2\), as proved by `energy_half` in `BilHalf`.

## Oscillatory estimates and the mean square

* `BilPrimes` proves the count \(3P/\log P\) from the central binomial
  coefficient at \(n=\lceil P\rceil\), allowing the extra prime \(n\).
* `BilFirst`, `BilStrip`, and `BilVDC` bound every reciprocal phase sum
  on a subinterval by \(14(\sqrt T+P/\sqrt T)\). For positive numerator
  \(A\), use the exact decrement \(A/(n(n+1))\) and \(T=A/P\).
  Group by the integer part of the decrement. Two narrow end strips
  of width \(\sqrt T/(4P)\) are counted using the spacing of successive
  decrements. On the remaining strip the reciprocal difference
  multiplier has real part one half and monotone imaginary part.
  Summing the telescoping identity gives the stated constant. The
  negative sign is covered by conjugation.
* `BilHat`, `BilEnvelope`, and `BilAbel` use finite differences for the
  Fourier amplitude. With \(t=Hr/P\), \(V(t)=\min(1,4/t^2)\), the amplitude
  is bounded by \(V(t)\), and each successive difference by \(8V(t)/P\).
  The bound for the product of two such amplitudes and summation by
  parts cost a factor 17.
* `BilSeries` proves the required three harmonic sums, uniformly in
  the upper cutoff. For the two first moments the comparison functions
  are piecewise primitives with tails \(4-4/t\) and
  \(6\sqrt2-8/\sqrt t\). The reciprocal-square sum is bounded by 7/4
  by telescoping.
* `BilSpacing`, `BilCross`, `BilFinite`, and `BilMean` use exact
  separation of reduced fractions, the inequality \(H^2\le X\le(4/3)^2H^2\),
  and a coefficient 320 in the cross-term bound. This yields
  \(320\cdot2\cdot8\cdot17=87040\) and
  \(320\cdot8^2=20480\), both below 100000. The diagonal is estimated
  by the strengthened second moment.
* `BilLimit` takes a common numerator cutoff to infinity by absolute
  summability of each denominator's harmonics. It then applies Cauchy's
  inequality over the actual prime subset. `Bil` returns both statements.

## Bounds for K

`BilKGeneral` and `BilK` derive three explicit bounds for all real
\(R\ge1\), with \(D=2\log R\). The available upper bounds for \(\log K\)
are \(8.70+D/4\), \(6.76+2D/7\), and \(7.64+4D/15\). The minimum can
be used via `kBound_envelope`. The manuscript's \(9+D/4\) follows by
monotonicity in `kBound_ray`. For a slope \(a/q\) the product check
uses the real factor \((3p/(p-1))^q/p^a\), which decreases in \(p\).
The last primes with factor above one are respectively 83, 47 and 61.
Finite prime ranges are checked in the kernel, with exact rational
arithmetic for the products. `exp_lower` gives certified lower bounds
on the target exponentials from Mathlib's lower bound for \(e\) and
\(1+u\le e^u\).

## Serial reproduction

After the modules in [trig.md](trig.md) and [local.md](local.md), run

```sh
for f in BilEuler BilDen BilCount BilNorm BilHalfDefs BilHalfFirst BilHalfCount BilHalf \
  BilPrimes BilFirst BilStrip BilVDC BilHat BilEnvelope BilAbel BilSeries BilSpacing \
  BilCross BilFinite BilMean BilLimit Bil BilKGeneral BilK
do
  ./run --build "Ptwo/$f.lean" || exit 1
done
./run test/bil.lean
./run test/bilk.lean
```

Both tests passed. All printed results depend only on the standard
`propext`, `Classical.choice`, and `Quot.sound` principles.

## Agreement with the indexed prime product

[PaperK.lean](../audit/PaperK.lean) provides a direct comparison
in terms of the sequence of primes. With zero-based indexing write
\(p_i\) for the prime of index i and put
\[
 Y_j=\prod_{0\le i<j}p_i,\qquad
 j(D)=\max\{m:Y_m\le e^D\},\qquad
 K(D)=\prod_{0\le i<j(D)}3p_i/(p_i-1).
\]
In the last formula each quotient is one factor of the product.
The inequality \(Y_m\ge m+1\) justifies the finite search in the
definition for all real \(D\ge0\). The i-th prime of any finite set
of primes in increasing order is at least \(p_i\), by induction.
Replacing the entries of a sorted set by the initial primes can
only decrease the ordinary product and increase the product of the
factors \(3p/(p-1)\). This gives the required upper bound, and
the squarefree primorial itself attains the extremum.

The checked statement is thus the equivalence of the general condition
`KBound R B` with \(K(\log(R^2))\le B\) for every \(R\ge1\).
This implies the bound by all three affine majorants used in the main
proof and proves the original \(K(D)<\exp(9+D/4)\).
The final common-square theorem rewrites the error in the manuscript's
variables \(D=\log(R^2)\), \(z=\log(H/P)\).
The file is a separate bridge to the paper. It is not imported by
the proof of the count. Check it with
`./run audit/PaperK.lean`. The output
gives the axiom reports for the six principal comparisons.
