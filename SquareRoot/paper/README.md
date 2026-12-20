# Primes in square-root intervals · Computations

[简体中文](README_CN.md)

[PDF](sieve.pdf) · [LaTeX](sieve.tex) · [Lean](../README.md)

Run from this directory on CPU.

~~~sh
python3 -E -B check.py
python3 -E -B check.py --pdf
~~~

The first command checks the source, enumerates the exponent region with rational arithmetic and verifies the counting identities. It requires Python 3.10+. The second also rebuilds the PDF and compares every rendered page. It requires Tectonic with a populated cache and the Poppler tools pdfinfo and pdftoppm.

[Exponent bounds](verify_level.py) · [Structural checks](verify_structure.py)
