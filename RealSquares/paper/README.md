# Almost primes between real squares · Computations

[简体中文](README_CN.md)

[PDF](squares.pdf) · [LaTeX](squares.tex) · [Lean](../README.md)

Run from this directory on CPU.

~~~sh
python3 -E -B check.py --records
python3 -E -B check.py --cpp-witnesses
python3 -E -B check.py
~~~

The first command uses Python 3.10+ to search the small intervals and verify both sets of recorded bounds over 2,108 closed panels and the infinite tail. The second repeats three C++ witness searches. The third runs the full calculation, regenerating both numerical certificates in temporary directories. It needs a POSIX shell, C++17 with 128-bit integers and directed rounding, MPFR, GMP and pkg-config.

[Primary calculation](support/result/) · [Half intervals and overlaps](support/real-extension/) · [Fixed-point calculation](support/coordinator/integer-audit/)
