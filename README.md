# Auto Mathematics

[简体中文](README_CN.md)

How can a proof about every real interval be checked by a computer? This repository follows two arguments from analytic number theory through their numerical estimates to formal statements in Lean 4.

| Result | Paper | Formal proof | Computations |
| --- | --- | --- | --- |
| [Almost primes between real squares](RealSquares/) | [PDF](RealSquares/paper/squares.pdf) · [TeX](RealSquares/paper/squares.tex) | [Ptwo.lean](RealSquares/Ptwo.lean) | [Reproduce](RealSquares/paper/) |
| [Primes in square-root intervals](SquareRoot/) | [PDF](SquareRoot/paper/sieve.pdf) · [TeX](SquareRoot/paper/sieve.tex) | [SqrtBound.lean](SquareRoot/SqrtBound.lean) | [Reproduce](SquareRoot/paper/) |

## The two results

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

## How the research worked

The [P₂ research prompt](prompt.txt) preserves the original integer problem and states the later real-variable goal separately. The square-root bound is an independent result from the wider research effort.

1. **Fix the quantifier.** A witness $m$ works exactly for $\sqrt m-1 < x < \sqrt m$. Testing integer bases alone leaves possible gaps. We turned the small range into a covering problem and checked strict overlap.
2. **Compare approaches before scaling up.** We estimated how much each sieve could gain even with ideal numerical parameters. For the almost-prime argument, ordering the prime factors gave constraints on Selberg weights. The quadratic form used to choose those weights also bounds a bilinear error.
3. **Turn experiments into inequalities.** Candidate weights and cutoffs came from numerical searches. We then bounded every closed parameter range, including its endpoints, and handled the infinite tail analytically. The paper programs expose the finite tests.
4. **Check the reasoning independently.** Separate attempts challenged the limits, constants and imported results. Lean then checked the deductions, sometimes using a different finite calculation. The [almost-prime map](RealSquares/notes/map.md) and [prime-bound map](SquareRoot/notes/map.md) explain where the proofs differ.

## What is formalized

Each project proves an implication from explicit literature inputs. This is the project's **L2** standard. The [five almost-prime inputs](RealSquares/DEPENDENCIES.md) and [four prime-bound inputs](SquareRoot/DEPENDENCIES.md) remain parameters. Neither theorem assumes RH or GRH. The numerical checks in the papers can be reproduced independently of Lean.

## Build both projects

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
