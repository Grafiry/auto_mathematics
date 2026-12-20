import Ptwo.ChooseCrossing
import Ptwo.ChooseVerified

/-!
# Existence of a valid cutoff for a run

The expensive bill is a separate, explicit computation. No result
about a particular bill is used to validate the cutoff parameters.
-/

noncomputable section
open Real Ptwo.Fixed Ptwo.Early Ptwo.Early.Calc
namespace Ptwo.Choose

structure Passed (v : Run) (Hmax : ℕ) : Prop where
  low : 217500000000 ≤ v.low
  a : 300000000 ≤ v.a
  ab : v.a ≤ v.amax
  b : v.amax ≤ 2000000000
  p : 37 ≤ v.pmin
  ratio : v.a*v.pmin ≤ v.amax*(v.pmin-1)
  small : v.pmin*S < expLo (mulL v.a v.low - bias0 v)
  ep : endPt v ≤ 3600000000
  k : 4990000000 ≤ v.scale
  kmax : scaleCheck v.scale Hmax = true
  n : 0 < v.n
  fine : 0 < v.fine

variable {v : Run} {Hmax : ℕ} {x : ℝ}

theorem passed (h : check v Hmax = true) : Passed v Hmax := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩,h₅⟩,h₆⟩,h₇⟩,h₈⟩,h₉⟩,h₁₀⟩,h₁₁⟩,h₁₂⟩ := h
  exact ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁,h₁₂⟩

theorem scale_ok {k : ℕ} (hl : 21.75 ≤ L x)
    (hhi : Hmax = 0 ∨ L x ≤ (Hmax:ℝ)/1000000) (h : scaleCheck k Hmax = true) :
    (2*lam*value k-1) * L x ≤ 1.2 := by
  have hl₀ : 0 ≤ L x := by linarith
  by_cases hk : 2*lam*value k-1 ≤ 0
  · exact (mul_nonpos_of_nonpos_of_nonneg hk hl₀).trans (by norm_num)
  rw [scaleCheck] at h
  split at h
  · have he := Nat.cast_le (α:=ℝ) |>.mpr (of_decide_eq_true h)
    norm_num [S] at he
    norm_num [lam,value,S] at hk
    linarith only [he,hk]
  · rename_i hn
    have he := Nat.cast_le (α:=ℝ) |>.mpr (of_decide_eq_true h)
    refine le_trans (mul_le_mul_of_nonneg_left (hhi.resolve_left hn) (not_le.mp hk).le) ?_
    norm_num [S] at he
    norm_num [lam,value,S]
    linarith only [he]

namespace Passed
variable (h : Passed v Hmax)
include h

theorem amax : value v.amax ≤ 0.2 :=
  (mono h.b).trans_eq (by norm_num [value,S])

theorem factor_bound : value v.a * factor v.pmin ≤ value v.amax := by
  have hm := h.p
  have hn : 1 < (v.pmin:ℝ) := by exact_mod_cast (show 1 < v.pmin by omega)
  rw [factor,← mul_div_assoc,div_le_iff₀ (sub_pos.mpr hn)]
  have he := mono h.ratio
  rw [Nat.mul_comm,Nat.mul_comm v.amax,v_multiple,v_multiple,Nat.cast_sub (by omega),
    Nat.cast_one] at he
  exact (mul_comm _ _).le.trans (he.trans_eq (mul_comm _ _))

theorem before (hrs : Rosser23) (ha : AxlerProduct) (hl : value v.low ≤ L x) :
    T v.pmin < value v.a * L x := by
  have hm := h.p
  have hp : 2 < (v.pmin:ℝ) := by exact_mod_cast (show 2 < v.pmin by omega)
  have hp₀ : 0 < v.pmin := by omega
  have he := (value_lt.mpr h.small).trans_le (exp_estimate _)
  rw [v_multiple,value_S,mul_one] at he
  have hl' := (log_lt_iff_lt_exp (by positivity : 0 < (v.pmin:ℝ))).mpr he
  rw [value_sub_max,lt_max_iff] at hl'
  have hln : 0 ≤ log v.pmin := log_nonneg (by linarith)
  have hb := hl'.resolve_right (not_lt.mpr hln)
  rw [bias0,value_add,v_eps] at hb
  have h₁ := (mark_logs hrs ha hp).1
  have h₂ := two_root v hp₀
  have h₃ := (mulL_le v.a v.low).trans (mul_le_mul_of_nonneg_left hl (nonneg _))
  linarith only [h₁,h₂,h₃,hb]

end Passed

theorem exists_valid (hrs : Rosser23) (ha : AxlerProduct)
    {v : Run} {Hmax : ℕ} {x : ℝ}
    (hx : 1 ≤ x) (hl : 21.75 ≤ L x) (hlo : value v.low ≤ L x)
    (hhi : Hmax = 0 ∨ L x ≤ (Hmax:ℝ)/1000000) (hok : check v Hmax = true)
    (ht : sumN (bill v) v.n < fail) : ∃ Z, Early.Valid v x Z := by
  have h := passed hok
  have hL : 0 < L x := by linarith
  have hmax := (mono h.ab).trans h.amax
  have hp := h.p
  obtain ⟨hu,hc⟩ := crossing_hi hrs ha hl hmax
  obtain ⟨Z,hpZ,hZ,hlZ,huZ⟩ := crossing (by omega : 2 ≤ v.pmin) (h.before hrs ha hlo) hu hc
  refine ⟨Z,hx,hl,hlo,?_,(le_div_iff₀ hL).mpr hlZ,?_,?_,h.amax,?_,hpZ,h.p,hZ,?_,
    scale_ok hl hhi h.kmax,h.n,h.fine,ht⟩
  · exact le_trans (by norm_num [value,S] : 21.75 ≤ value 217500000000) (mono h.low)
  · rw [div_le_iff₀ hL]
    exact huZ.trans ((mul_right_comm _ _ _).le.trans
      (mul_le_mul_of_nonneg_right h.factor_bound hL.le))
  · exact le_trans (by norm_num [value,S] : 0.03 ≤ value 300000000) (mono h.a)
  · exact (mono h.ep).trans_eq (by norm_num [value,S])
  · exact le_trans (by norm_num [value,S] : 0.499 ≤ value 4990000000) (mono h.k)

end Ptwo.Choose
