# Auto Mathematics

[简体中文](README_CN.md)

Four studies in analytic number theory. The first two include Lean 4 formalizations. The other two include mathematical proofs and reproducible numerical checks.

| Result | Paper | Lean 4 | Computations |
| --- | --- | --- | --- |
| [Almost primes between real squares](RealSquares/) | [PDF](RealSquares/paper/squares.pdf) · [TeX](RealSquares/paper/squares.tex) | [Ptwo.lean](RealSquares/Ptwo.lean) | [Reproduce](RealSquares/paper/) |
| [Primes in square-root intervals](SquareRoot/) | [PDF](SquareRoot/paper/sieve.pdf) · [TeX](SquareRoot/paper/sieve.tex) | [SqrtBound.lean](SquareRoot/SqrtBound.lean) | [Reproduce](SquareRoot/paper/) |
| [Arithmetic cancellation on zeta zeros and prime gaps](ZeroPhases/) | [PDF](ZeroPhases/gaps.pdf) · [TeX](ZeroPhases/gaps.tex) | Not yet formalized | [Reproduce](ZeroPhases/) |
| [Almost primes in short intervals · exponent 0.4345](ShortP2/) | [PDF](ShortP2/short-p2.pdf) · [TeX](ShortP2/short-p2.tex) | Not yet formalized | [Reproduce](ShortP2/) |

## The four results

**Almost primes.** For every real $x\ge 1$ there is an integer $m$ satisfying

$$
x^2 < m < (x+1)^2,\qquad \Omega(m)\le 2.
$$

The function $\Omega$ counts prime factors with multiplicity. A prime square qualifies. Write $N_2(x)$ for the number of such integers. If $\log(x+1)\ge 14$, then

$$
N_2(x)>\frac{x+1/2}{210\log(x+1)}.
$$

**Primes.** For real $z$ tending to infinity, the prime counting function satisfies

$$
\limsup_{z\to\infty}\frac{(\pi(z+\sqrt z)-\pi(z))\log z}{\sqrt z}\le 3.
$$

This is an asymptotic upper bound. The first result, in contrast, includes every base starting at one.

**Zeta zeros and prime gaps.** Under Dirichlet GRH, the modulus of the phase average in the paper is at most $0.935043+o(1)$ as $T\to\infty$ with $X\ge T^2$ and $X=T^{2+o(1)}$. Combining this estimate with the square-root interval bound above gives the following asymptotic inequality for consecutive primes.

$$
\limsup_{n\to\infty}\frac{p_{n+1}-p_n}{\sqrt{p_n}\log p_n}<0.772481.
$$

**Almost primes in general short intervals.** For every sufficiently large real $X$, set $H=X^{0.4345}$. The open interval $(X,X+H)$ contains at least $cH/\log X$ integers with at most two prime factors counted with multiplicity, for a fixed $c>0$. This unconditional asymptotic result gives no explicit starting point and is independent of the all-range square theorem.

## How the research worked

The [P₂ research prompt](prompt.txt) preserves the original integer problem and states the later real-variable goal separately. The square-root bound is an independent result from the wider research effort.

1. **Fix the quantifier.** A witness $m$ works exactly for $\sqrt m-1 < x < \sqrt m$. Testing integer bases alone leaves possible gaps. We turned the small range into a covering problem and checked strict overlap.
2. **Compare approaches before scaling up.** We estimated how much each sieve could gain even with ideal numerical parameters. For the almost-prime argument, ordering the prime factors gave constraints on Selberg weights. The quadratic form used to choose those weights also bounds a bilinear error.
3. **Turn experiments into inequalities.** Candidate weights and cutoffs came from numerical searches. We then bounded every closed parameter range, including its endpoints, and handled the infinite tail analytically. The paper programs expose the finite tests.
4. **Check the reasoning independently.** Separate attempts challenged the limits, constants and imported results. Lean then checked the deductions, sometimes using a different finite calculation. The [almost-prime map](RealSquares/notes/map.md) and [prime-bound map](SquareRoot/notes/map.md) explain where the proofs differ.

## What is formalized

Each of the first two projects proves an implication from explicit literature inputs. This is the project's **L2** standard. The [five almost-prime inputs](RealSquares/DEPENDENCIES.md) and [four prime-bound inputs](SquareRoot/DEPENDENCIES.md) remain parameters. Neither of these two theorems assumes RH or GRH. The numerical checks in the papers can be reproduced independently of Lean.

## Build the two Lean projects

Install Git, Python 3.10+ and [elan](https://github.com/leanprover/elan). Each project pins Lean 4.34.0-rc2 and its own Lake dependencies. Run from the repository root.

~~~sh
for project in SquareRoot RealSquares; do
  (
    set -e
    cd "$project"
    lake exe cache get
    python3 -E -B verify.py
  ) || exit 1
done
~~~

Each verifier builds its project, replays the declarations in the Lean kernel and checks the reported axioms. The first run downloads dependencies. For CPU verification of the papers see the [almost-prime guide](RealSquares/paper/README.md) and [prime-bound guide](SquareRoot/paper/README.md).

The third study needs only Python 3.10+ for its numerical checks. From the repository root run

~~~sh
python3 -E -B ZeroPhases/check.py --sieve SquareRoot/paper/sieve.tex
~~~

The fourth study also requires a C++17 compiler with 128-bit integers and directed rounding. See the [short-interval guide](ShortP2/README.md).

~~~sh
python3 -E -B ShortP2/check.py
~~~
