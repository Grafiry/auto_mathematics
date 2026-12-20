import Ptwo.GramDefs
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# All squarefree indices up to exp r

The exponent k and coefficient c are independent parameters. Every
shift of r in a prime-marginal comparison keeps k and c unchanged.
-/

noncomputable section
open Finset Real
namespace Ptwo.Full

def support (r : ℝ) : Finset ℕ := (Icc 1 ⌊exp r⌋₊).filter Squarefree

def raw (D : ℝ) : ℝ :=
  ∑ d ∈ (Icc 1 ⌊D⌋₊).filter Squarefree, 1 / (d.totient:ℝ)

/-- Ramaré and Akhilesh (2017), pp. 275–277, equation (1.1) and
Theorem 1.2, weakened to the constant 4 in the abstract. The original
cutoff d ≤ D is inclusive. The decimal enclosure is wider than the
digits supplied after Theorem 1.1. See notes/full.md. -/
def RamareAkhilesh : Prop :=
  ∃ C : ℝ, 1.33258227 ≤ C ∧ C ≤ 1.33258228 ∧
    ∀ D : ℝ, 1 ≤ D → |raw D - (log D + C)| ≤ 4 / Real.sqrt D

def kernel (k c r t : ℝ) := 1 / (1 + c * exp (k*(t-r)))

def weight (k c r : ℝ) (d : ℕ) := (1/(d.totient:ℝ)) * kernel k c r (log d)

def F (k c r : ℝ) := Gram.G (support r) (weight k c r)

def J (k c r : ℝ) (q : ℕ) := Gram.J (support r) (weight k c r) q

def Hpair (k c r : ℝ) (q v : ℕ) := Gram.Hpair (support r) (weight k c r) q v

def halfNorm (R c : ℝ) (S : Finset ℕ) (y : ℕ → ℝ) :=
  ∑ d ∈ S, (d.totient:ℝ) * y d ^ 2 * (1 + c*Real.sqrt (d/R))

end Ptwo.Full
