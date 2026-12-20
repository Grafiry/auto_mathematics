# Primes in square-root intervals

[简体中文](README_CN.md)

[Paper](paper/sieve.pdf) · [Proof map](notes/map.md) · [Inputs](DEPENDENCIES.md) · [Numerical checks](paper/)

For real $z$ the asymptotic upper bound is

$$
\limsup_{z\to\infty}\frac{(\pi(z+\sqrt z)-\pi(z))\log z}{\sqrt z}\le 3.
$$

The interval excludes the left endpoint and includes the right. For each $\varepsilon>0$, the normalized count is eventually at most $3+\varepsilon$. The proof takes four explicit literature inputs and gives no numerical starting point. Open [`RootSieve.square_root_interval`](SqrtBound.lean) to see its exact type.

## Build and inspect

Run the first block in this directory with Git, elan and Python 3.10+. The second block prints the theorem signatures and repeats the kernel replay.

~~~sh
lake exe cache get
python3 -E -B verify.py
~~~

~~~sh
./run test/accept.lean
./run --replay
~~~

[Back to the research strategy](../README.md#how-the-research-worked)
