# Removal of the stationary-phase amplitude

The theorem `RootSieve.amplitudeBound : AmplitudeBound` requires no
external theorem parameters. Its bound holds for arbitrary finite
index sets and nonnegative V under exactly the hypotheses in
`AmplitudeDefs.lean`.

## Proof

The fixed function $g(t)=\psi(\exp t)\exp(t/2)$ has support contained
in $[\log(1/2),\log 3]$. The smoothness of the window implies that
$g$ is a Schwartz function. Mathlib's Fourier inversion on Schwartz
space gives, for $y>0$,

$$
\psi(y)\sqrt{y}=\int_{\mathbb R}\widehat g(\xi)e(\xi\log y)\,d\xi.
$$

At the saddle point,
$\log y=\tfrac12\log(x/(M^2 c\ell))+\tfrac12\log k$.
Consequently the only extra factor involving $k$ at frequency $\xi$
is the common sequence $a_k=e(\xi\log(k)/2)$. It has norm one at
every integer. The factors depending on the outer indices have modulus
one apart from $\sqrt{M/(2\ell)}$, bounded by $8M/\sqrt F$ throughout
the dual range.

The proof checks integrability of every term and the two finite sums
before commuting them with the integral. Summing the norms over outer
indices inside the integral permits direct application of the uniform
root mean bound at each frequency. The final constant is
$\max(1,8\int_{\mathbb R}|\widehat g(\xi)|\,d\xi)$.

## Reproduction

Build `AmplitudeDefs` and its prerequisites in the pinned project,
then run

```sh
./run --build SqrtBound/AmpFourier.lean
./run --build SqrtBound/AmpWave.lean
./run --build SqrtBound/Amp.lean
./run test/reduceAmpAudit.lean
```

The audit checks the exact type and prints the dependencies of eight
declarations. Every inspected declaration uses only `propext`,
`Classical.choice`, and `Quot.sound`.
