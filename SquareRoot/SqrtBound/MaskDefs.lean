import SqrtBound.Defs

noncomputable section
open Finset
open scoped ComplexConjugate
namespace RootSieve

def mult (H r s k : ℕ) : ℕ :=
  (((Icc 1 H) ×ˢ (Icc 1 H)).filter (fun u => u.1 * s = u.2 * r + k)).card

def eligible (H r s q : ℕ) : Prop :=
  ∃ a ≤ H, ∃ b ≤ H, a*s ≡ b*s+q [MOD r]

def corr (I : Finset ℕ) (f : ℕ → ℂ) (q : ℕ) : ℂ :=
  ∑ k ∈ I with k+q ∈ I, f (k+q) * conj (f k)

open Classical in
def ShiftBound : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (H K Q r s : ℕ),
    1 ≤ H → 1 ≤ Q → Q ≤ K → 1 ≤ r → r ≤ K → 1 ≤ s → s ≤ 4*r →
    Nat.Coprime r s →
    ∀ (I : Finset ℕ), I ⊆ Icc K (4*K) → ∀ f : ℕ → ℂ, UnitCoeffs f →
    ‖∑ k ∈ I, (mult H r s k : ℂ) * f k‖ ^ 2 ≤
      C * (1 + Real.log (2 + H + K + r + (s : ℝ))) ^ 4 * (1 + (H : ℝ) / r) ^ 2 *
      ((K : ℝ) ^ 2 / Q + (K : ℝ) / Q *
        ∑ q ∈ Icc 1 Q with eligible H r s q, ‖corr I f q‖)

end RootSieve
