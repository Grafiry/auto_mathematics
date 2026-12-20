# The earlier marked primes

This note describes the proof in `EarlyData` through `Early`. For
\(L=\log(x+1)\ge21.75\), the range here is
\(Z\le p<\exp(0.35L)\). Put
\[
 T_p=T(p),\qquad t=T_p/L,\qquad
 r=K L-T_p/2,\quad z=r/T_p,\quad R=\exp(\lambda r).
\]
Here \(K\) is a fixed lower approximation to
\((1/2+0.595/L_{\rm max})/\lambda\) on each outer range, with
the second summand zero for the unbounded range.
The exact hypotheses are in [EarlyDefs](../Ptwo/EarlyDefs.lean).
The proof uses \(K\ge0.499\) and \((2\lambda K-1)L\le1.2\).
It follows that \(R\ge e^3\), \(R<e^{L/2}\), and \(R^2\le3.33H/p\).
The initial coefficient is \(A=\sqrt{L-\log p}\). The set Q contains
precisely the constrained primes that occur in the selected support.

## A row estimate with an individual denominator

For the [Gram dual](gram.md), write G for the total mass and
\(J_q,H_{qv}\) for the single and joint marginals with their prime
multipliers. Use a number \(b\ge1/G\), positive upper estimates
\(U_q\ge J_q\), and symmetric nonnegative \(V_{qv}\), with
\(V_{qv}\le H_{qv}\) off the diagonal and
\(V_{qv}\le b U_q U_v\) everywhere. Choose \(h_q>0\). Set
\[
 D_q=\left(Ab-\frac{(A-\sqrt{\log q})_+}{U_q}\right)_+,\qquad
 e_q=\frac{b U_q}{q}+
  \frac1{h_q}\sum_{v\in Q}
       \left(bU_v-\frac{V_{qv}}{U_q}\right)\frac{h_v}{v}.
\]
If \(e_q\le\eta_q<1\), there is a feasible square of cost at most
\[
 A^2 b+\sum_{q\in Q}\frac{U_q D_q^2}{q(1-\eta_q)}.
\]
In [Row](../Ptwo/Row.lean), apply the weighted row inequality to the
matrix \(b-V_{qv}/(U_qU_v)\) with comparison vector \(h_q U_q/q\).
Completing one square per coordinate gives this inequality. The
self-term is included conservatively. No spectral norm or inverse of
a numerically constructed matrix is assumed.

## The row integral

Use [the deterministic measure](cell-mass.md) with \(\beta=0.999999\),
\(c=3\), and \(\kappa=0\). This gives
\(G=\beta T_p j(z)\). Here choose b exactly \(1/G\) and U exactly J.
Since Q requires an actual factor of a positive-mass index, J is
strictly positive on Q. The square-root cell and test vector are
\[
 w\in[\ell_q,h_q]=
 \left[\sqrt{T_q/T_p},\sqrt{T_q^+/T_p}\right].
\]
The union lies in \([1/4,1]\). For distinct q and v, use
\(V_{qv}=\beta T_p j(z-h_q^2-h_v^2)\). Use the same expression
also on the diagonal of the comparison matrix. The required inequality
\(V_{qv}\le J_qJ_v/G\) follows from the lower marginals and
\[
 j(z-a-b)j(z)\le j(z-a)j(z-b)\qquad(a,b\ge0).
\]
[LogConcave](../Ptwo/LogConcave.lean) proves this by monotonicity of
increments of j on the nonnegative line and the zero extension.
It also proves the ratio monotonicity needed in the interval evaluation.

Let e dominate the width of every contributing cell on the original
linear scale divided by \(T_p\). Take
\(d\ge(2+1/(p_{\min}-1))e\). The refined marginal estimate and the
Lipschitz inequality for F give, throughout the cell,
\[
 \frac{J_q}{G}\le U(w)=
 \min\left(1,\frac{j(z-w^2)+d}{j(z)}\right).
\]
Also \(h_q^2-w^2\le d/2\). For a point y in the v cell the joint
numerator therefore dominates \(j(z-w^2-d-y^2)\) in units of
\(\beta T_p\). The geometric identity \(h_v/v\le2(h_v-\ell_v)\)
and the preceding nonnegative comparison allow extension of the
integral to the whole interval. With the [moment M](moment.md), this gives
\[
 e_q\le\frac1{p_{\min}}+
 \frac1w\left[
 \min\left(\frac32,\frac{M(z)+1.5d}{j(z)}\right)
 -\frac{M(z-w^2-d)}{j(z-w^2)+d}\right].
\]
The subtraction stays inside the row comparison until after summation.
The code proves the two alternatives before taking their minimum.
This is [EarlyMoment](../Ptwo/EarlyMoment.lean).

## Charging the contribution of one cell

Take \(0\le\alpha\le A/\sqrt{T_p}\),
\(0<U\le1\) with \(U(w)\le U\), and \(0<g_0\le j(z)\).
If E bounds the preceding right-hand side and \(E<1\), set
\[
 D\ge \left(1.00000603-\alpha(1-U)/w\right)_+ .
\]
Since \(\log q\le\lambda T_q\) and
\(\sqrt\lambda\le1.00000603\), [EarlyCharge](../Ptwo/EarlyCharge.lean)
gives
\[
 \frac{J_q D_q^2}{1-e_q}
 \le w^2\,\frac{D^2}{U(1-E)\,\beta g_0}.
\]
The row estimate used length in w. This last estimate uses length in
\(w^2\), for which the cell width is \(h_q^2/q\). Under the actual
row choice \(\eta_q=e_q\) the bound is valid for every point in the
cell. Thus one may split that cell across several numerical intervals
without changing the row.

[EarlyBin](../Ptwo/EarlyBin.lean) uses that
\(j(z-w^2)/j(z)\) and \(M(z)/j(z)\) increase weakly with z
where the denominators are positive. The lower ratio in the subtraction
uses monotonicity of \(M(y)/(j(y+d)+d)\) at \(y=z-w^2-d\).
The proof directly handles y ≤ 0 and natural-number subtraction.
If the integer degree or a denominator were to fail its guard, a
sentinel would prevent the outer success test.
[EarlyPrice](../Ptwo/EarlyPrice.lean) and
[EarlyTotal](../Ptwo/EarlyTotal.lean) prove the conversion between the
rounded formula, the finite interval cover and the row estimate.

## From a row to all marked primes

The exact minimizer of the true Gram problem is chosen before the
outer panel. A bound on any feasible vector thus bounds this one
minimizer even where a prime cell crosses a panel boundary.
In particular the optimal cost is independent of the quadrature
point. This step occurs in [Early](../Ptwo/Early.lean).

For the normalized local norm, write the subtracted amount as
\(e^{-\gamma}(1/t-1)\), with t the *actual* left endpoint.
If \(\ell\le t\le1\), \(b_0\ge(T_p-\log p)/T_p\), and k is the
rounded correction before dividing by \(\beta g_0\), the remaining
positive part is bounded by
\[
 (1/\ell-1)\left(\frac1{\beta g_0}-e^{-\gamma}\right)
    +\frac{b_0+k}{\beta g_0}.
\]
The directed implementation permits rounding the positive denominator
further down. This cancellation handles the otherwise rapidly varying
leading term for small t.
[EarlyBands](../Ptwo/EarlyBands.lean) and
[EarlyDiscount](../Ptwo/EarlyDiscount.lean) account for the shift
from logarithms to prime cells with the actual lower bound on the prime.
See [the summation step](early-sum.md) and
[the final assembly](finish.md) for the two telescoping sums and all
strict budget comparisons.
