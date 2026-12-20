# Literature parameters and software boundary

The four theorems exported from [Ptwo.lean](Ptwo.lean) use ordinary
Lean parameters of type Prop. `Ptwo.real_squares`,
`Ptwo.quantitative_real_squares` and `Ptwo.integer_squares` take the five
statements below. `Ptwo.large_range` takes just the last four.

| Name | Source | Form and point of use |
|---|---|---|
| `Ptwo.Buthe` | J. Büthe, *An analytic method for bounding ψ(x)*, Math. Comp. **87** (2018), 1991–2009, [v2, Theorem 2, (1.6) and (1.7)](https://arxiv.org/pdf/1511.02032v2#page=2) | For integers 1423 ≤ t ≤ 10¹⁹ the difference t − θ(t) is at most 1.95√t. For integers 1 ≤ t ≤ 10¹⁹ it is greater than 0.05√t. The [small-base argument](notes/small.md) explains the integer restriction and the failure of the real version near 1427. |
| `Ptwo.Rosser23` | J. B. Rosser and L. Schoenfeld, [Illinois J. Math. **6** (1962), Theorem 23, (4.10), p. 73](https://denisevellachemla.eu/Rosser-Schoenfeld-1962.pdf#page=10) | The normalized reciprocal product over primes at most x is strictly between log x and log x + 2/√x for 2 ≤ x ≤ 10⁸. Only this restricted interval is used. |
| `Ptwo.AxlerProduct` | C. Axler, [Integers **18** (2018), A52, Proposition 9, (6.2) and its proof, p. 19](https://math.colgate.edu/~integers/s52/s52.pdf#page=19) | The reciprocal-product inequalities for x ≥ 50,000,000. For the upper bound on the direct product the parameter uses the exponential estimate in the proof and the stated logarithmic tail bound. The typographical issue in (6.3) is addressed in [products.md](notes/products.md). |
| `Ptwo.DickmanLaw` | R. Arratia, A. D. Barbour and S. Tavaré, [Combin. Probab. Comput. **8** (1999), 408–409, (1.1), (2.5) and the paragraph after (2.6)](https://www.columbia.edu/cu/simontavare/STpapers-pdf/ABT99a.pdf#page=2) | Existence of the ordinary Dickman density after multiplying by exp(γ). [Dickman.lean](Ptwo/Dickman.lean) states its initial data, continuity, integrability, total mass, differential and integral identities. All prime-product, moment and approximation statements are internal. |
| `Ptwo.Full.RamareAkhilesh` | O. Ramaré and P. Akhilesh, [Colloq. Math. **147** (2017), absolute value bound in abstract, (1.1), constant after Theorem 1.1, pp. 275–277](https://www.impan.pl/shop/en/publication/transaction/download/product/92047) | The sum of 1/φ(d) over squarefree d ≤ D differs from log D + C by at most 4/√D, uniformly for real D ≥ 1, with 1.33258227 ≤ C ≤ 1.33258228. The endpoint D = 1 is immediate. The constant 4 is checked against the paper's earlier estimates in [ramare-check.md](notes/ramare-check.md). The smoothed and shifted versions are proved inside this project. |

The explicit types and their order can be inspected in
[test/accept.lean](test/accept.lean). The parameter definitions occur
in [Buthe](Ptwo/Buthe.lean), [Product](Ptwo/Product.lean),
[Dickman](Ptwo/Dickman.lean), and [FullDefs](Ptwo/FullDefs.lean).
In particular the Riemann hypothesis, Dirichlet GRH, and facts about
the zeros used in the separate prime-gap papers are absent. The
project has no external premise about almost primes in short intervals.
The analytic estimates for the local and common Selberg squares
and the numerical certificates are proved by the project.

## Software

* The [toolchain pin](lean-toolchain) is Lean 4.34.0-rc2, commit
  `6a10ac8c22beadecabdbb0919c2b50214762f91d`.
* [lake-manifest.json](lake-manifest.json) gives repository names and
  exact revisions for mathlib
  `bbcd1968ee6950abe88b85dba6995da346c4b2a8` and the eight transitive
  packages. The verification driver compares each installed Git commit
  with this manifest and checks for tracked changes.
* The trusted proof boundary consists of the Lean kernel, the standard
  logical assumptions reported by Lean and the pinned imported library
  objects, together with the explicit hypotheses above. The local
  verification rechecks the project declarations against that library
  environment. The project does not bootstrap Lean or rebuild every
  library dependency from source.
* Python, the optional input search, and the decimal renderings of logs
  do not certify any mathematical claim. The proofs use exact rational
  inequalities and kernel reduction. The generators can be rerun in a
  fresh directory with [regenerate.py](regenerate.py). They require
  Python 3.9 or later and its standard library only.

The five literature inputs would themselves have to be supplied as
Lean proofs to close the theorem beyond this project's L2 standard.
The axiom inventory addresses a separate question from the validity
and applicability of the five hypotheses.
