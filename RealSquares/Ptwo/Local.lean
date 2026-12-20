import Ptwo.BilDefs
import Ptwo.LocalMatrix
import Ptwo.LocalCheck
import Mathlib.Analysis.Complex.ExponentialBounds

/-! The two local estimates for the original cost on the open band. -/
noncomputable section
open Finset Real
open scoped BigOperators
namespace Ptwo.Local
open Trig

def cap (R : ℝ) : ℝ :=
  if R < Real.exp 3 then 1 else if R < Real.exp 10 then 0.415 else 0.35

lemma cap_nonneg (R : ℝ) : 0 ≤ cap R := by unfold cap; split_ifs <;> norm_num
lemma cap_le (R : ℝ) : cap R ≤ 1 := by unfold cap; split_ifs <;> norm_num

private lemma exp_three : 20 ≤ Real.exp 3 := by
  have h := pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 3
  rw [← Real.exp_nat_mul] at h
  norm_num at h
  linarith

private lemma exp_ten : 8000 ≤ Real.exp 10 := by
  have h := pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 10
  rw [← Real.exp_nat_mul] at h
  norm_num at h
  linarith

lemma rowSum_real {d : ℕ} {R : ℝ} (hd : Squarefree d) (hdR : (d:ℝ) ≤ R) :
    rowSum d ⌊R⌋₊ ≤ cap R * R^3 := by
  have hr := (Nat.cast_nonneg d).trans hdR
  have hM := Nat.le_floor hdR
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _)
    (Nat.floor_le hr) 3) (cap_nonneg R))
  unfold cap
  split
  · exact (checked_rows hd hM).trans
      (mul_le_mul_of_nonneg_right (by split <;> norm_num) (by positivity))
  · rename_i h
    have h20 : 20 ≤ ⌊R⌋₊ := Nat.le_floor (by norm_num; exact exp_three.trans (not_lt.mp h))
    split
    · simpa only [not_lt.mpr h20,↓reduceIte] using checked_rows hd hM
    · rename_i h10
      exact large_rows hd hM (Nat.le_floor (by norm_num; exact exp_ten.trans (not_lt.mp h10)))

lemma row_set {S : Finset ℕ} {R : ℝ} (hS : ∀ f ∈ S, Squarefree f ∧ (f:ℝ) ≤ R)
    {d : ℕ} (hd : Squarefree d) (hdR : (d:ℝ) ≤ R) :
    (∑ f ∈ S, (f:ℝ)^2 * row d f) ≤ cap R * R^3 := by
  refine le_trans ?_ (rowSum_real hd hdR)
  apply sum_le_sum_of_subset_of_nonneg
  · intro f hf
    exact mem_Icc.mpr ⟨Nat.pos_of_ne_zero (hS f hf).1.ne_zero,Nat.le_floor (hS f hf).2⟩
  · exact fun f _ _ ↦ mul_nonneg (sq_nonneg _) (row_nonneg d f)

lemma row_bound {S : Finset ℕ} {x R C t : ℝ} {a : ℕ}
    (hx : 1 ≤ x) (ha : 0 < a) (hr : 0 < R) (hC : 0 ≤ C) (ht : 0 < t)
    (hc : Cubic (H x) a R C) (hscale : R^2 ≤ t*H x/a)
    (hS : ∀ d ∈ S, Squarefree d ∧ (d:ℝ) ≤ R)
    {d : ℕ} (hd : Squarefree d) (hdR : (d:ℝ) ≤ R) :
    (∑ f ∈ S, ((d:ℝ)/f) * |entry x a d f|) ≤
      (2*C*zeta 3*t^3*cap R) * (d.totient:ℝ) * ((d:ℝ)/R)^3 := by
  have hh := H_pos hx
  have hz := zeta_nonneg 3
  have hcap := cap_nonneg R
  have hscale' : (a:ℝ)/H x ≤ t/R^2 := by
    rw [div_le_div_iff₀ hh (by positivity),mul_comm (a:ℝ)]
    exact (le_div_iff₀ (by positivity)).mp hscale
  calc
    _ ≤ ∑ f ∈ S, (2*C*zeta 3*((a:ℝ)/H x)^3 * ((d:ℝ)^3*d.totient)) *
        ((f:ℝ)^2 * row d f) := by
      apply sum_le_sum
      intro f hf
      have hf' := Nat.pos_of_ne_zero (hS f hf).1.ne_zero
      have he := entry_bound hx ha hr hC hc ⟨hd,(hS f hf).1⟩ hdR (hS f hf).2
      refine (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ (d:ℝ)/f)).trans_eq ?_
      field_simp
    _ ≤ 2*C*zeta 3*(t/R^2)^3 * ((d:ℝ)^3*d.totient) * (cap R * R^3) := by
      rw [← mul_sum]
      exact mul_le_mul (by gcongr) (row_set hS hd hdR)
        (sum_nonneg fun f _ ↦ mul_nonneg (sq_nonneg _) (row_nonneg d f)) (by positivity)
    _ = _ := by field_simp

theorem local_form {S : Finset ℕ} {x R c C t : ℝ} {a : ℕ}
    (hx : 1 ≤ x) (ha : 0 < a) (hr : 0 < R) (hC : 0 ≤ C) (ht : 0 < t)
    (hc : Cubic (H x) a R C) (hscale : R^2 ≤ t*H x/a)
    (hbudget : 2*C*zeta 3*t^3*cap R ≤ c)
    (hS : ∀ d ∈ S, Squarefree d ∧ (d:ℝ) ≤ R) (y : ℕ → ℝ) :
    cost x a S y ≤ localNorm R c S y / a := by
  rw [le_div_iff₀' (by positivity : 0 < (a:ℝ)),← sub_le_sub_iff_right (sqNorm S y)]
  refine (cost_rows (x:=x) (a:=a) (S:=S)
    (fun d hd ↦ Nat.pos_of_ne_zero (hS d hd).1.ne_zero) y).trans ?_
  rw [localNorm,sqNorm,← sum_sub_distrib]
  apply sum_le_sum
  intro d hd
  have h := row_bound hx ha hr hC ht hc hscale hS (hS d hd).1 (hS d hd).2
  refine (mul_le_mul_of_nonneg_left h (sq_nonneg (y d))).trans ?_
  calc
    _ ≤ y d^2 * (c * d.totient * ((d:ℝ)/R)^3) := by gcongr
    _ = _ := by ring

end Ptwo.Local
namespace Ptwo
open Trig Local

theorem localBound : LocalBound := by
  intro x a R S y hx ha hr hscale hS
  have hr' := zero_lt_one.trans_le hr
  have hc := cubic_global (Trig.H_pos hx) (by exact_mod_cast ha : 0 < (a:ℝ)) hr'
  refine local_form hx ha hr' (by norm_num) (by norm_num) hc hscale ?_ hS y
  refine le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left zeta_three (by norm_num : (0:ℝ) ≤ 2*0.08))
      (by norm_num : (0:ℝ) ≤ 2^3)) (cap_nonneg R)) ?_
  unfold cap rowConst
  split_ifs <;> norm_num

theorem localTight : LocalTight := by
  intro x a R S y hx ha hr hscale hS
  have hr' := zero_lt_one.trans_le hr
  have hc := cubic_tight (by exact_mod_cast ha : 0 < (a:ℝ)) hr' hscale
  have hbudget : 2*(1/(6*π))*zeta 3*(1:ℝ)^3*cap R ≤ 0.128 := by
    have hz := zeta_nonneg 3
    calc
      _ ≤ 2*(1/(6*3.14))*1.203*(1:ℝ)^3*1 := by
        have hπ := Real.pi_gt_d2.le
        gcongr
        · exact cap_nonneg _
        · exact zeta_three
        · exact cap_le _
      _ ≤ _ := by norm_num
  refine (local_form hx ha hr' (by positivity) zero_lt_one hc
    (by simpa using hscale) hbudget hS y).trans ?_
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro d hd
  have hd' := (div_le_one hr').mpr (hS d hd).2
  exact mul_le_mul_of_nonneg_left (add_le_add_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by positivity) hd' (by norm_num))
      (by positivity)) _) (by positivity)

end Ptwo
