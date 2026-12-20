# Almost primes between real squares

[简体中文](README_CN.md)

[Paper](paper/squares.pdf) · [Proof map](notes/map.md) · [Inputs](DEPENDENCIES.md) · [Numerical checks](paper/)

For every real $x\ge 1$, there is an integer $m$ with

$$
x^2 < m < (x+1)^2,\qquad \Omega(m)\le 2.
$$

Multiplicity counts. The same file gives the integer case and a strict lower bound for the count when $\log(x+1)\ge14$. The proof takes five explicit literature inputs. Open [`Ptwo.real_squares`](Ptwo.lean) to see its exact type.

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
