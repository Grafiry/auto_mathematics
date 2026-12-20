# Arithmetic cancellation on zeta zeros and gaps between consecutive primes

[简体中文](README_CN.md) · [Paper](gaps.pdf) · [LaTeX](gaps.tex) · [Overview](../README.md)

**Lean 4 — Not yet formalized.** Both phase theorems and the prime-gap corollary assume Dirichlet GRH, including RH for the Riemann zeta function. All three estimates are asymptotic and supply no numerical starting point.

## Phases at the zeros

Let $\gamma$ run over the positive ordinates of nontrivial zeros, counted with multiplicity. For every fixed $0\le\tau<1/2$, Theorem 1 gives cancellation uniformly over $T^2\le X\le T^{2+\tau}$. For $X\ge T^2$ with $X=T^{2+o(1)}$, Theorem 2 strengthens the bound to

$$
\left|\frac{\sum_{\gamma>0}w(\gamma/(2\pi T))X^{i\gamma}}
{\sum_{\gamma>0}w(\gamma/(2\pi T))}\right|\le 0.935043+o(1).
$$

The weight $w$ may be any fixed nonnegative smooth function of compact support on the positive half-line with positive integral. The result also holds for the indicator of $[1,2]$, selecting heights in $[2\pi T,4\pi T]$.

## Consecutive primes

Write $p_n$ for the $n$th prime. Equation (22) in Section 8 uses the unconditional Theorem 1 of the [square-root interval paper](../SquareRoot/paper/sieve.pdf) to bound primes outside the target interval. Only the gap corollary needs this extra input. It gives

$$
\limsup_{n\to\infty}\frac{p_{n+1}-p_n}{\sqrt{p_n}\log p_n}<0.772481.
$$

## Reproduction

Run from this directory with Python 3.10 or later.

~~~sh
python3 -E -B check.py --sieve ../SquareRoot/paper/sieve.tex
~~~

This checks equation (22) against the cited theorem and recomputes the phase constants, integrals and final rational inequality. The [arithmetic notes](verification/NOTES.md) explain the independent calculations. Only the Python standard library is needed. The tests require no zero tables or GPU. They cover the finite calculations. The paper supplies the asymptotic arguments.
