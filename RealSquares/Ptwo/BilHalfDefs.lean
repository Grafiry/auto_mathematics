import Ptwo.BilDefs

/-! Stronger bilinear remainder using one half of a power of d/R. The
coefficient norm in the main term is unchanged. -/
noncomputable section
open Finset
namespace Ptwo

def halfNorm (R : ℝ) (S : Finset ℕ) (y : ℕ → ℝ) : ℝ :=
  ∑ d ∈ S, (d.totient:ℝ) * y d ^ 2 * Real.sqrt (d/R)

def BilinearHalfBound : Prop :=
  ∀ (x P R K : ℝ) (A S : Finset ℕ) (y : ℕ → ℝ),
    1 ≤ x → 0 < P → 100 ≤ Real.log P → 1 ≤ R → 0 < K → KBound R K →
    (∀ p ∈ A, p.Prime ∧ P ≤ (p:ℝ) ∧ (p:ℝ) ≤ 2*P) →
    (∀ d ∈ S, Squarefree d ∧ (d:ℝ) ≤ R) →
    |(∑ p ∈ A, cost x p S y) - sqNorm S y * ∑ p ∈ A, 1 / (p:ℝ)| ≤
      halfNorm R S y * Real.sqrt (bilErrorSq (H x) P R K)

end Ptwo
