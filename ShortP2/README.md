# Almost primes in short intervals · exponent 0.4345

[简体中文](README_CN.md) · [Paper](short-p2.pdf) · [LaTeX](short-p2.tex) · [Overview](../README.md)

**Lean 4 — Not yet formalized.** The result is unconditional and asymptotic. It requires no Riemann hypothesis.

## Theorem

Let $N_2(X,H)$ count integers $m$ in the open interval $(X,X+H)$ with $\Omega(m)\le 2$. Prime factors are counted with multiplicity, so a prime square qualifies. For every sufficiently large real $X$,

$$
N_2(X,H)\gg \frac{H}{\log X},\qquad H=X^{0.4345}.
$$

Equivalently, there are constants $c>0$ and $X_0$ independent of $X$ such that $N_2(X,H)\ge cH/\log X$ whenever $X\ge X_0$. The paper gives no numerical value for $X_0$.

## Context

[Iwaniec and Laborde](https://doi.org/10.5802/aif.848) obtained exponent $9/20$ and [Jie Wu](https://doi.org/10.1007/s11425-010-4039-y) obtained $101/232=0.4353448\ldots$. The present manuscript lowers the exponent to $0.4345$ and gives the counting bound above. Section 1 explains the comparison between backward and forward intervals.

The [real-square theorem](../RealSquares/) covers every base starting at one. This paper treats shorter intervals. The two proofs are independent.

## Reproduction

Run the following command in this directory with Python 3.10+ and a C++17 compiler supporting 128-bit integers and directed binary64 rounding. Set CXX to select a compiler.

~~~sh
python3 -E -B check.py
~~~

- [check.py](check.py) checks file digests, theorem text, citations and labels, builds the numerical programs in a temporary directory and runs both cross-checks serially.
- [cert.cpp](cert.cpp) bounds the integral. [arithmetic.py](arithmetic.py) uses rational arithmetic for the final comparison. The lower main term exceeds the upper deductions by $36666550689/10^{14}>0.00036$.
- The [panel checks](verification/panels/) and [integral checks](verification/integrals/) provide two independent implementations. The accompanying log files contain the expected numerical outputs used for exact comparisons.

Use python3 -E -B check.py --primary-only for the main calculation alone. The checks cover finite inequalities. The paper gives the asymptotic arguments. Computations use the CPU and require no network, prime tables or zero data. To rebuild the PDF run tectonic -X compile short-p2.tex.
