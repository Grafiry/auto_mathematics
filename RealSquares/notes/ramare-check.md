# Independent check of the constant in the full-support estimate

The parameter `Ptwo.Full.RamareAkhilesh` uses the bound \(4/\sqrt D\).
Its source is O. Ramaré and P. Akhilesh,
[Colloquium Mathematicum 147 (2017), 275–314](https://www.impan.pl/shop/en/publication/transaction/download/product/92047).
The publisher PDF inspected has SHA-256
`ffc348ae762b391353b4ee4eaa6b8c4dffe6f6aba85278ab494bfd4bf1524aa0`.
The abstract on p. 275 states the absolute value inequality with
constant 4 for D > 1. At D = 1 the sum is 1 and the error is at
most 0.33258228. This avoids a reversal of the letters in the
explanation of the starred O notation immediately above Theorem 1.1
on p. 276. We use the explicitly displayed absolute value inequality
in the abstract. Equation (1.1) and the line specifying c₀ on p. 276
fix the sum and constant. The estimate also fixes its additive
constant uniquely by taking D to infinity.

For comparison, the statement of Theorem 1.2 on p. 277 gives
3.95, and the proof on p. 311 mentions 3.9800. The suggested
choice of 5.526 in a discussion of parameters in [1,2) is outside
that interval. Here is a check avoiding that choice. It also shows why
the weaker bound suffices independently of the printed optimization.

For \(G_1(D)=\sum_{n\le D}\mu^2(n)/\varphi(n)\), use the
multiplicative function g given by
\[
 g(p)=\frac1{p-1},\qquad g(p^2)=-\frac p{p-1},\qquad
 g(p^k)=0\quad(k\ge3).
\]
The convolution of g with the constant one function is
\(\mu^2(n)n/\varphi(n)\), as is seen on prime powers. The series
of \(|g(m)|(1+\log m)/m\) converges by comparison with the prime
series of \((1+\log p)/p^2\). Its convergence also implies the integral
condition on the tail \(G^\sharp\) in Theorem 1.3. The Euler product
of the signed series at 1 is 1. Inserting \(\log m\) gives
\(-\sum_p\log p/(p(p-1))\), since the terms for p and its square
have opposite signs and the other local products are one.
Consequently the main term is exactly \(\log D+c_0\).

Write \(a=3/2\). For \(D\ge100\), every argument of
\(G^\sharp\) in Theorem 1.3 is at least \(D/a>49\).
By (4.1)–(4.2) at q = 1 this is the tail in Lemma 8.5, and the
partial absolute sum is the quantity in Lemma 6.1. Those lemmas
give \(0.508/\sqrt t\) and \(4.95\sqrt t\), respectively.
After multiplying by \(\sqrt D\), the continuous tail in Theorem 1.3
therefore costs at most \(2\cdot0.508\sqrt a\). The finite a-sum has
only the index 1. Its boundary correction involves
\(R(1)=1-\gamma\). The last term has coefficient \(6/11\).
Combining these estimates gives
\[
 \sqrt D\,|G_1(D)-\log D-c_0|
 \le 0.508\bigl(2\sqrt a+1+
        \sqrt a\,|\log a-(1-\gamma)|\bigr)
       +\frac{6\cdot4.95}{11\sqrt a}<4 .
\]
The final strict inequality is proved in
[ramareConstant.lean](../test/ramareConstant.lean) using only the
proved bounds for the Euler–Mascheroni constant and the logarithms
of two and three. On \(1\le D\le100\), p. 311 gives the direct
bound \(1.5/\sqrt D\) with both endpoints included.

This additional source check is separate from the main implication.
The project keeps Theorem 1.2 in its weakened form as a literature
parameter. The auxiliary scalar test does not prove Theorem 1.3 or
the two source lemmas inside Lean.

We also tested the small range in [published_ranges.py](../audit/published_ranges.py)
using only integers. For each integer from 1 through 100 we compute
the totient by counting coprime residues and test squarefreeness by trial
division. For each constant stretch of the sum we enclose the two
extreme logarithms, allow the full quoted interval for c₀ and multiply
the larger absolute deviation by the right endpoint's square root.
Squaring both sides implements the last comparison. The largest
enclosure is at most 1.450601 on the first interval. This additional
diagnostic concerns the source's range on [1,100]. It is not used to
prove a premise inside the Lean project.
