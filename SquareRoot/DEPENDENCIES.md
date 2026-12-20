# What the kernel proof assumes

The four mathematical assumptions are explicit arguments of both exported
prime-counting theorems. The intermediate analytic proposition
`RootSieve.bilinear` has only the last two. The data are ordinary
propositions. None is declared as an axiom or obtained by computation.

| Lean parameter | Exact source and scope | Formal application |
|---|---|---|
| `Sieve.IwaniecUpper` | H. Iwaniec, [Acta Arith. 37 (1980), 307–320, Theorem 1, (1), (2), (7), (9)](https://matwbn.icm.edu.pl/ksiazki/aa/aa37/aa37127.pdf#page=2). Upper half with all primes, density one, 0 < s ≤ 3. | [SieveInputs](SqrtBound/SieveInputs.lean) and [notes](notes/sieve.md). Both single-factor restrictions are kept. The coefficients work for every input sequence and X. Density, real weights, error absorption and the value s = 2 are proved here. |
| `Sieve.MertensProduct` | [Mertens' product, Sariols Quiles, Theorem A.6](https://diposit.ub.edu/server/api/core/bitstreams/2de3e408-da0a-443d-929f-672ba53447e2/content#page=73). Also implied by [Rosser and Schoenfeld (1962), (3.28), (3.30)](https://denisevellachemla.eu/Rosser-Schoenfeld-1962.pdf#page=7). | The reciprocal product over p < y, with y ≥ 2 real, differs from exp(γ) log y by a bounded amount. See [notes](notes/sieve.md) and the independent [endpoint derivation](audit/MertensBridge.lean). |
| `VD.Vandehey12` | J. Vandehey, [Theorem 1.2, (2)–(4), version 1](https://arxiv.org/pdf/1205.0090#page=3), [Q. J. Math. 65 (2014), 1461–1502](https://doi.org/10.1093/qmath/hat040). General weighted van der Corput transform with endpoint terms. | [VDInput](SqrtBound/VDInput.lean) records the smoothness, size, inverse and half-weight requirements. [Notes](notes/vdc.md) explain the parameter mapping. The choice of endpoints and all reciprocal-phase calculations are internal. |
| `DoubleLargeSieve` | O. Robert and P. Sargos, [J. Reine Angew. Math. 591 (2006), 1–20, Lemma 8, (6.1)–(6.3)](https://perso.univ-st-etienne.fr/rool6510/robert-2006-crelle.pdf#page=12). Two finite lists with coordinates bounded by 32 and unit-bounded coefficients, X ≥ 1. | [DoubleSieve](SqrtBound/DoubleSieve.lean) uses the squared version. The [counting argument](notes/double.md) supplies both ordered close-pair counts. |

The full declarations, including the scopes of uniform constants, appear
in the output of `./run test/accept.lean`. Supporting definitions are printed by
the files in [test](test). The three standard logical axioms used here
are `propext`, `Classical.choice` and `Quot.sound`. A list of these axioms
alone says nothing about the four explicit hypotheses, which must be
read separately.

## Software and verification boundary

Lean 4.34.0-rc2, commit `6a10ac8c22beadecabdbb0919c2b50214762f91d`.
Mathlib commit `bbcd1968ee6950abe88b85dba6995da346c4b2a8`.
The [lock file](lake-manifest.json) lists the eight transitive packages
and repositories. The acceptance build reuses library objects for those
dependencies at the specified revisions and rebuilds every local proof.
The replay starts from the imported Lean/mathlib environment. No claim is
made to have rebuilt the Lean compiler or reconstructed every library
object from source. Python is used for orchestration, source comparison
and reporting. All algebra, finite counting, analytic deductions and
exponent comparisons used in the theorem are in Lean.

The dependency inventory lists the reachable
project declarations and the first library names each branch encounters.
To regenerate it after building, run `./run audit/Inventory.lean` and save
standard output as a TSV file. It inspects both the types and the bodies,
including theorem bodies. It checks every encountered axiom set before
emitting the three columns. The first column distinguishes project code
from the library boundary. The last column gives the fully qualified name.
The second column gives the module Lean associates with that name.
There are 860 reachable local names and 1,889 distinct boundary names.
The latter are Lean and library declarations, separate from the four
literature parameters above.
