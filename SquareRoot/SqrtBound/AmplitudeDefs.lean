import SqrtBound.TransformDefs

noncomputable section
open Finset
namespace RootSieve

def twistRoot (x : ℝ) (c l : ℕ) (a : ℕ → ℂ) (k : ℕ) : ℂ :=
  a k * wave (radPhase x c k l)

def rootMean (H : ℕ) (x L : ℝ) (A : Finset Triple) (I : Finset ℕ) (a : ℕ → ℂ) : ℝ :=
  ∑ j ∈ A ×ˢ dual L,
    ‖∑ k ∈ I, (mult H j.1.2.1 j.1.2.2 k : ℂ) * twistRoot x (den j.1) j.2 a k‖

def leadMean (ψ : ℝ → ℝ) (M H : ℕ) (x L : ℝ) (A : Finset Triple) (I : Finset ℕ) : ℝ :=
  ∑ u ∈ A, ‖∑ k ∈ I, (mult H u.2.1 u.2.2 k : ℂ) *
    ∑ l ∈ dual L, leading ψ M x (den u) k l‖

def AmplitudeBound : Prop :=
  ∀ ψ : ℝ → ℝ, Window ψ → ∃ C : ℝ, 1 ≤ C ∧
   ∀ (M H : ℕ) (x F : ℝ) (A : Finset Triple) (I : Finset ℕ) (V : ℝ),
    1 ≤ M → 0 < x → 0 < F → (∀ u ∈ A, 1 ≤ den u) → (∀ k ∈ I, 1 ≤ k) →
    0 ≤ V → (∀ a : ℕ → ℂ, UnitCoeffs a → rootMean H x (F/M) A I a ≤ V) →
    leadMean ψ M H x (F/M) A I ≤ C * (M / Real.sqrt F) * V

end RootSieve
