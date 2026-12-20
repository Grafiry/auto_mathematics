import SqrtBound.Wave
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! A general literature input with lists indexed by finite sets. See notes/double.md. -/
noncomputable section
open Finset
open scoped ComplexConjugate
namespace RootSieve

def near {α : Type} (S : Finset α) (u : α → ℝ) (X : ℝ) :=
  (S ×ˢ S).filter fun p => |u p.1 - u p.2| ≤ 1/X

/-- The square of Robert–Sargos, Lemma 8, at fixed coordinate bound 32. -/
def DoubleLargeSieve : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ (α β : Type) (S : Finset α) (J : Finset β),
    S.Nonempty → J.Nonempty →
    ∀ (a : α → ℂ) (b : β → ℂ) (u : α → ℝ) (v : β → ℝ) (X : ℝ),
    (∀ i ∈ S, ‖a i‖ ≤ 1) → (∀ j ∈ J, ‖b j‖ ≤ 1) →
    (∀ i ∈ S, |u i| ≤ 32) → (∀ j ∈ J, |v j| ≤ 32) → 1 ≤ X →
    ‖∑ i ∈ S, ∑ j ∈ J, a i * b j * wave (X * u i * v j)‖^2 ≤
      C * X * (near S u X).card * (near J v X).card

def DoubleNormBound (D : ℝ) : Prop :=
  ∀ (α β : Type) (S : Finset α) (J : Finset β)
    (b : β → ℂ) (u : α → ℝ) (v : β → ℝ) (X : ℝ),
    (∀ j ∈ J, ‖b j‖ ≤ 1) →
    (∀ i ∈ S, |u i| ≤ 32) → (∀ j ∈ J, |v j| ≤ 32) → 1 ≤ X →
    (∑ i ∈ S, ‖∑ j ∈ J, b j * wave (X * u i * v j)‖)^2 ≤
      D * X * (near S u X).card * (near J v X).card

private lemma polar (z : ℂ) : ∃ a : ℂ, ‖a‖ ≤ 1 ∧ a*z = (‖z‖:ℂ) := by
  by_cases hz : z = 0
  · exact ⟨0, by simp, by simp [hz]⟩
  have h₀ : 0 < ‖z‖ := norm_pos_iff.mpr hz
  refine ⟨conj z / (‖z‖:ℂ), ?_, ?_⟩
  · rw [norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg h₀.le,
      div_self h₀.ne']
  · rw [mul_comm, ← mul_div_assoc, Complex.mul_conj']
    have hn : (‖z‖:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h₀.ne'
    field_simp

theorem double_norm (h : DoubleLargeSieve) : ∃ D : ℝ, 1 ≤ D ∧ DoubleNormBound D := by
  obtain ⟨D,hD,h⟩ := h
  refine ⟨D,hD,?_⟩
  intro α β S J b u v X hb hu hv hX
  have hd := zero_lt_one.trans_le hD
  have hx := zero_lt_one.trans_le hX
  rcases S.eq_empty_or_nonempty with rfl|hS
  · simp only [sum_empty, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    positivity
  rcases J.eq_empty_or_nonempty with rfl|hJ
  · simp only [sum_empty, norm_zero, sum_const_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow]
    positivity
  let f (i : α) := ∑ j ∈ J, b j * wave (X * u i * v j)
  choose a ha ha' using fun i => polar (f i)
  have H := h _ _ S J hS hJ a b u v X (fun i _ => ha i) hb hu hv hX
  have he : ∑ i ∈ S, ∑ j ∈ J, a i * b j * wave (X * u i * v j) =
      ((∑ i ∈ S, ‖f i‖ : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [← ha' i, show f i = _ from rfl, mul_sum]
    simp only [mul_assoc]
  rw [he, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at H
  exact H

end RootSieve
