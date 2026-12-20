import Ptwo.GramEntries
import Ptwo.GramKKT

/-!
# Exact finite quadratic minimization

Both extrema are attained. A bound proved for all nonnegative dual
multipliers supplies actual admissible coefficients for the charge
construction. No matrix inversion or rounding of these coefficients
is required.
-/

noncomputable section
open Finset
namespace Ptwo.Gram

variable {S Q : Finset ℕ} {g : ℕ → ℝ} {A B : ℝ}

theorem exact_duality (h : Data S Q g) (hA : 0 ≤ A) :
    ∃ y a : ℕ → ℝ, Feasible S Q A y ∧ Positive Q a ∧
      obj S g y = A^2/G S g + dual S Q g A a ∧
      (∀ y', Feasible S Q A y' → obj S g y ≤ obj S g y') ∧
      (∀ b, Positive Q b → dual S Q g A b ≤ dual S Q g A a) := by
  obtain ⟨a,ha⟩ := maximizing h hA
  refine ⟨primal S Q g A a, a, feasible_optimum h ha, ha.1, ?_, ?_, ?_⟩
  · rw [dual_eq h, attained h ha]
  · intro y hy
    rw [attained h ha]
    exact weak h hy ha.1
  · intro b hb
    rw [dual_eq h, dual_eq h]
    exact ha.2 b hb

theorem construct (h : Data S Q g) (hA : 0 ≤ A)
    (hb : ∀ a, Positive Q a → A^2/G S g + dual S Q g A a ≤ B) :
    ∃ y, Feasible S Q A y ∧ obj S g y ≤ B := by
  obtain ⟨y,a,hy,ha,he,_⟩ := exact_duality h hA
  exact ⟨y,hy,he.trans_le (hb a ha)⟩

theorem unconstrained (h₁ : 1 ∈ S) (hg : ∀ d ∈ S, 0 < g d) (hA : 0 ≤ A) :
    ∃ y, base S y = A ∧ obj S g y = A^2/G S g ∧
      ∀ y', base S y' = A → obj S g y ≤ obj S g y' := by
  have h : Data S ∅ g := ⟨h₁,hg,by simp⟩
  obtain ⟨y,a,hy,_,he,hmin,_⟩ := exact_duality h hA
  exact ⟨y,hy.1,by simpa [dual] using he,fun y' hy' => hmin y' ⟨hy',by simp⟩⟩

end Ptwo.Gram
