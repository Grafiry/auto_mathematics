import Ptwo.RepeatCheck
import Ptwo.Cells
import Ptwo.ChargeDefs
import Ptwo.BilKGeneral

/-! A common finite radius and an elementary estimate for the remaining
large squares. -/
noncomputable section
open Real Finset
namespace Ptwo.Repeat

def cutoff (x : ℝ) : ℝ := Real.exp (0.35 * L x)
def marks (x Z : ℝ) : Finset ℕ := below (cutoff x) \ below Z
def radius (x : ℝ) : ℕ := if 40 ≤ L x then 560 else 36
def modulus (Z : ℝ) : ℕ := if 37 ≤ Z then d31 else d19

def coeff (x Z : ℝ) : ℝ :=
  if 37 ≤ Z then (if 40 ≤ L x then 0.372 else 0.483)
  else (if 40 ≤ L x then 0.404 else 0.494)

variable {x Z : ℝ} {p : ℕ}

lemma mem_marks : p ∈ marks x Z ↔ p.Prime ∧ Z ≤ (p:ℝ) ∧ (p:ℝ) < cutoff x := by
  rw [marks,mem_sdiff,mem_below,mem_below]
  exact ⟨fun h ↦ ⟨h.1.2,le_of_not_gt fun hu ↦ h.2 ⟨hu,h.1.2⟩,h.1.1⟩,
    fun h ↦ ⟨⟨h.2.2,h.1⟩,fun h' ↦ (not_lt.mpr h.2.1) h'.1⟩⟩

lemma cutoff_range (hl : 21.75 ≤ L x) :
    1 < cutoff x ∧ cutoff x ≤ Real.exp (L x/2) := by
  exact ⟨Real.one_lt_exp_iff.mpr (by linarith),Real.exp_le_exp.mpr (by linarith)⟩

lemma radius_low (x : ℝ) : 36 ≤ radius x := by unfold radius; split <;> norm_num
lemma radius_pos (x : ℝ) : 0 < radius x := by linarith [radius_low x]

lemma row_le (x : ℝ) : rowConst (radius x) ≤ 0.64 := by
  have he : Real.exp 3 ≤ (36:ℝ) := by
    have h := pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_d9.le 3
    rw [← Real.exp_nat_mul] at h
    norm_num at h
    linarith
  have hr : Real.exp 3 ≤ radius x := he.trans (by exact_mod_cast radius_low x)
  rw [rowConst,ite_eq_right (not_lt.mpr hr)]
  split <;> norm_num

private lemma radius_num (hl : 21.75 ≤ L x) :
    (radius x:ℝ)^2 + 1 ≤ 2 * Real.exp (0.3 * L x) := by
  unfold radius
  split
  · rename_i h
    have he := Bil.K.exp_lower 12 (by norm_num : (0:ℝ) ≤ 0)
    norm_num at he
    have hle := Real.exp_le_exp.mpr (show (12:ℝ) ≤ 0.3 * L x by linarith)
    norm_num
    linarith
  · have he := Bil.K.exp_lower 6 (by norm_num : (0:ℝ) ≤ 0.525)
    have hle : Real.exp ((6:ℕ)+0.525) ≤ Real.exp (0.3*L x) :=
      Real.exp_le_exp.mpr (by norm_num; linarith)
    norm_num at he hle ⊢
    linarith [Real.exp_le_exp.mpr hle]

lemma radius_ok (hx : 1 ≤ x) (hl : 21.75 ≤ L x)
    (hp : p.Prime) (hu : (p:ℝ) < cutoff x) :
    (radius x:ℝ)^2 ≤ 2*H x/((p^2:ℕ):ℝ) := by
  have hp0 := hp.pos
  have h : (p:ℝ)^2 ≤ Real.exp (0.7*L x) := by
    refine (pow_le_pow_left₀ (Nat.cast_nonneg p) hu.le 2).trans_eq ?_
    unfold cutoff
    rw [← Real.exp_nat_mul]
    congr 1
    norm_num
    ring
  have he : Real.exp (0.3*L x)*Real.exp (0.7*L x) = x+1 := by
    rw [← Real.exp_add,show 0.3*L x+0.7*L x = L x by ring,L,Real.exp_log (by linarith)]
  rw [Nat.cast_pow,le_div_iff₀ (by positivity)]
  have h₁ := mul_le_mul_of_nonneg_right (radius_num hl) (Real.exp_pos (0.7*L x)).le
  have h₂ := Real.one_le_exp (show 0 ≤ 0.7 * L x by linarith)
  unfold H
  linarith only [he,h₁,h₂,mul_le_mul_of_nonneg_left h (sq_nonneg (radius x:ℝ))]

lemma exp_lower_third (hl : 21.75 ≤ L x) : 1000 ≤ Real.exp (L x/3) := by
  have he := Bil.K.exp_lower 7 (by norm_num : (0:ℝ) ≤ 0)
  norm_num at he
  exact le_trans (by linarith : (1000:ℝ) ≤ Real.exp 7)
    (Real.exp_le_exp.mpr (by linarith))

theorem tail_bound (hx : 1 ≤ x) (hl : 21.75 ≤ L x) :
    Charge.tail x (L x) (cutoff x) ≤ 3.41 * L x * Real.exp (-(L x)/3) := by
  have he := exp_lower_third hl
  have hh := Trig.H_pos hx
  have hl0 : 0 < L x := by linarith
  have hx' : Real.exp (L x) = x+1 := Real.exp_log (by linarith : 0 < x+1)
  have hL : 1000 ≤ Real.exp (L x) := he.trans (Real.exp_le_exp.mpr (by linarith))
  have hscale : 0.999 * Real.exp (L x) ≤ H x := by unfold H;linarith
  have hs : 1.43 ≤ Real.exp (L x / 60) := by
    have hh' := Bil.K.exp_lower 0 (by norm_num : (0:ℝ) ≤ 0.3625)
    norm_num at hh'
    exact le_trans (by linarith : (1.43:ℝ) ≤ Real.exp 0.3625)
      (Real.exp_le_exp.mpr (by linarith))
  have hc : 1.429 * Real.exp (L x/3) ≤ cutoff x - 1 := by
    have heq : Real.exp (L x/60)*Real.exp (L x/3) = cutoff x := by
      rw [← Real.exp_add,cutoff]
      congr 1
      ring
    linarith [mul_le_mul_of_nonneg_right hs (Real.exp_pos (L x/3)).le]
  have h₁ := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2)
    (by positivity : 0 < 1.429 * Real.exp (L x/3)) hc
  have h₂ := div_le_div_of_nonneg_left (by positivity : 0 ≤ 2*Real.exp (2*L x/3))
    (by positivity : 0 < 0.999 * Real.exp (L x)) hscale
  rw [Charge.tail,neg_div,Real.exp_neg]
  refine (mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) hl0.le).trans ?_
  rw [show Real.exp (L x) = Real.exp (2*L x/3)*Real.exp (L x/3) by
    rw [← Real.exp_add]; congr 1;ring]
  field_simp
  norm_num

end Ptwo.Repeat
