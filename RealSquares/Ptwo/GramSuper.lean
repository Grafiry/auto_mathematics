import Ptwo.GramNeumann

/-!
# Upper solutions and the residual check

The positive row vector allows zero coordinates of D and z by an
arbitrarily small perturbation. The same row test turns a one-sided
residual into a rigorous upper solution.
-/

noncomputable section
open Finset
namespace Ptwo.Gram

variable {I : Finset ℕ} {t D h z : ℕ → ℝ} {C : ℕ → ℕ → ℝ} {η ε : ℝ}

def Above (I : Finset ℕ) (t D : ℕ → ℝ) (C : ℕ → ℕ → ℝ) (z : ℕ → ℝ) :=
  ∀ i ∈ I, step I t C (D+z) i ≤ z i

def Residual (I : Finset ℕ) (t D : ℕ → ℝ) (C : ℕ → ℕ → ℝ)
    (z h : ℕ → ℝ) (ε : ℝ) :=
  ∀ i ∈ I, step I t C (D+z) i - z i ≤ ε * h i

def perturb (z h : ℕ → ℝ) (ε : ℝ) (i : ℕ) := z i + ε*h i

theorem perturb_step (I : Finset ℕ) (t D : ℕ → ℝ) (C : ℕ → ℕ → ℝ)
    (z h : ℕ → ℝ) (ε : ℝ) (i : ℕ) :
    step I t C (D + perturb z h ε) i = step I t C (D+z) i + ε * step I t C h i := by
  unfold step applyC
  rw [mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun j _ => by simp only [scaled, Pi.add_apply, perturb]; ring

theorem residual_above (hr : RowTest I t C h η) (hη : η < 1)
    (hε : 0 ≤ ε) (hs : Residual I t D C z h ε) :
    Above I t D C (perturb z h (ε/(1-η))) := by
  intro i hi
  have hden := sub_pos.mpr hη
  have hstep : step I t C h i ≤ η*h i := hr i hi
  rw [perturb_step]
  have he : ε*h i + ε/(1-η)*(η*h i) = ε/(1-η)*h i := by
    field_simp
    ring
  change _ ≤ z i + ε/(1-η)*h i
  linarith only [hs i hi,he,mul_le_mul_of_nonneg_left hstep
    (div_nonneg hε hden.le)]

theorem super_positive (hc : MatrixOK I C) (ht : ∀ i ∈ I, 0 < t i)
    (hd : Positive I D) (hz : ∀ i ∈ I, 0 < D i + z i)
    (hs : Above I t D C z) (x : ℕ → ℝ) :
    form I t D C x ≤ energy I t D + dot I (scaled t D) z := by
  have hu : ∀ i ∈ I, 0 < scaled t (D+z) i := fun i hi => mul_pos (ht i hi) (hz i hi)
  have hs' : ∀ i ∈ I, D i + applyC I C (scaled t (D+z)) i ≤ scaled t (D+z) i/t i := by
    intro i hi
    rw [scaled, mul_div_cancel_left₀ _ (ht i hi).ne', Pi.add_apply]
    exact add_le_add le_rfl (hs i hi)
  refine (super_bound hc hd hu hs' x).trans_eq ?_
  unfold energy dot
  rw [← sum_add_distrib]
  exact sum_congr rfl fun i _ => by simp only [scaled, Pi.add_apply]; ring

theorem super_nonnegative (hc : MatrixOK I C) (ht : ∀ i ∈ I, 0 < t i)
    (hh : ∀ i ∈ I, 0 < h i) (hr : RowTest I t C h η) (hη : η < 1)
    (hd : Positive I D) (hz : Positive I z) (hs : Above I t D C z) (x : ℕ → ℝ) :
    form I t D C x ≤ energy I t D + dot I (scaled t D) z := by
  let p := dot I (scaled t D) h
  have hp : 0 ≤ p := sum_nonneg fun i hi =>
    mul_nonneg (mul_nonneg (ht i hi).le (hd i hi)) (hh i hi).le
  have hbound : ∀ e : ℝ, 0 < e →
      form I t D C x ≤ energy I t D + dot I (scaled t D) z + e*p := by
    intro e he
    have hz' : ∀ i ∈ I, 0 < D i + perturb z h e i := by
      intro i hi
      exact add_pos_of_nonneg_of_pos (hd i hi)
        (add_pos_of_nonneg_of_pos (hz i hi) (mul_pos he (hh i hi)))
    have hs' : Above I t D C (perturb z h e) := by
      intro i hi
      rw [perturb_step, perturb]
      have hl : step I t C h i ≤ h i :=
        (hr i hi).trans (mul_le_of_le_one_left (hh i hi).le hη.le)
      exact add_le_add (hs i hi) (mul_le_mul_of_nonneg_left hl he.le)
    refine (super_positive hc ht hd hz' hs' x).trans_eq ?_
    rw [add_assoc]
    congr 1
    unfold p dot
    rw [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by unfold perturb; ring
  by_contra! hl
  let d := form I t D C x - (energy I t D + dot I (scaled t D) z)
  have hd' : 0 < d := sub_pos.mpr hl
  have hp' : 0 < p+1 := by positivity
  have he : 0 < d/(p+1) := div_pos hd' hp'
  have hlt : d/(p+1)*p < d := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ hp']
    linarith only [hd']
  have h := hbound _ he
  unfold d at *
  linarith only [h, hlt]

end Ptwo.Gram
