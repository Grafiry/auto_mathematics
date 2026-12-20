# Window, harmonic sums and open-band mass

`Ptwo.massBound : MassBound` has no external hypotheses. The same
calculation also supplies the signed expansion used in both square
estimates. All modules start from the shared definitions of \(H,X,W,w\)
and the exact open band in `Ptwo/Defs.lean`.

* `TrigBasic` integrates the window against \(e^{2\pi i u v}\). With
  \(s(y)=\sin(y)/y\), continued by one at zero, the answer is
  \(s(2\pi u)+s(2\pi u+\pi)/2+s(2\pi u-\pi)/2\). The transform is
  real and even. The polynomial identity
  \(2\pi u(1-4u^2)\widehat W(u)=\sin(2\pi u)\) holds everywhere, with
  values 1 and 1/2 separately proved at 0 and ±1/2.
* `TrigDecay` avoids a grid certificate for the cubic bound. For
  \(z=2u-1\) between zero and 0.42 the fifth order sine polynomial gives
  \(\sin(\pi z)\le\pi z(1-1.48 z^2)\). Two monotonicity arguments
  establish that polynomial bound from Mathlib's lower cubic estimate.
  The difference \(0.64(2+z)-(1+z)^2(1-1.48z^2)\) is the sum
  \(1.48(z-0.32)^2z(z+2.64)+2.829056(z-0.312)^2+
  0.005233664z+0.004608372736\). For \(z\ge0.42\) the bound by
  one for absolute sine suffices. The proof also handles \(u<1/2\)
  and gives the sharper cubic coefficient \(1/(6\pi)\) for \(u\ge1\).
* `TrigPoisson` proves the twisted Poisson identity for arbitrary real
  centre, positive width and step, and arbitrary real twist. It uses
  Mathlib's `Real.tsum_eq_tsum_fourier_of_rpow_decay_of_summable`,
  with continuity at the window endpoints and summability of the
  transformed translates proved explicitly. `TrigZeta` proves
  \(\zeta(3)\le1.203\) from ten terms and a telescoping rational tail.
* `TrigLattice` checks the exact correspondence between multiples in
  the finite band and the integer lattice, with no endpoint loss when
  either square is integral. Positive and negative modes pair by
  conjugation.
* `TrigSift` and `TrigRam` add one prime at a time. Write \(D_d\)
  for the signed basis `ram d`. When \(p\nmid d\), the normalized
  mean of \(D_{pd}\) on multiples of \(a\) is the mean for \(d,a\)
  minus that for \(d,ap\). On the Fourier side the difference deletes
  the modes divisible by \(p\) and changes the overall sign. Hence
  each positive reduced numerator appears once, together with its
  conjugate. The zero mode is present only at denominator one.
  The identical recurrence applied to the cubic majorant gives the
  exact factor \(\prod_{p\mid d}(1-p^{-3})\).
* `TrigMass` proves the denominator-wise bound and takes \(d=a=1\)
  for the strict lower bound on total weight.

Run the following in the project directory, using the pinned Mathlib.

```sh
./run --build Ptwo/Defs.lean
./run --build Ptwo/TrigBasic.lean
./run --build Ptwo/TrigDecay.lean
./run --build Ptwo/TrigPoisson.lean
./run --build Ptwo/TrigZeta.lean
./run --build Ptwo/TrigLattice.lean
./run --build Ptwo/TrigSift.lean
./run --build Ptwo/TrigRam.lean
./run --build Ptwo/TrigMass.lean
./run test/trig.lean
```

The test passed. Every printed theorem uses only the standard
`propext`, `Classical.choice`, and `Quot.sound` principles.
