import Ptwo.EarlyDefs
import Ptwo.EarlyCharge

/-! Fixed-point primitives for the row calculation. -/
noncomputable section
open Finset Real
namespace Ptwo.Early
open Fixed Calc

@[simp] lemma value_max (a b : ℕ) : value (max a b) = max (value a) (value b) := mono.map_max
@[simp] lemma value_min (a b : ℕ) : value (min a b) = min (value a) (value b) := mono.map_min

lemma value_sum {I : Finset ℕ} {f : ℕ → ℕ} :
    value (∑ i ∈ I, f i) = ∑ i ∈ I, value (f i) := by
  rw [value,Nat.cast_sum, Finset.sum_div]
  rfl

lemma v_one : value 1 = 0.0000000001 := by norm_num [value,S]
lemma v_lam : value 10000120500 = lam := by norm_num [value,S,lam]
lemma v_root : value 10000060300 = lamsqrt := by norm_num [value,S,lamsqrt]
lemma v_beta : value 9999990000 = beta := by norm_num [value,S,beta]
lemma v_moment : value 15000000000 = 1.5 := by norm_num [value,S]
lemma v_half : value (S/2) = 1/2 := by norm_num [value,S]
lemma v_eps : value 2000000 = 0.0002 := by norm_num [value,S]
lemma v_start : value 3500000000 = 0.35 := by norm_num [value,S]
lemma v_eg : value 5614594700 = 0.56145947 := by norm_num [value,S]
lemma v_fail : value fail = 1000 := by norm_num [fail,value,S]

lemma lower_sub (a b : ℕ) : value a - value b ≤ value (a-b) := by
  rw [value_sub_max]
  exact le_max_left _ _

lemma v_up (a : ℕ) {b : ℕ} (hb : 0 < b) : value a / b ≤ value (divUp a b) := by
  have hh := le_ceil a hb
  rw [value,value,div_right_comm]
  exact div_le_div_of_nonneg_right hh scale_pos.le

lemma v_multiple (a b : ℕ) : value (a*b) = (a:ℝ)*value b := by
  rw [value,value,Nat.cast_mul,mul_div_assoc]

lemma v_floor (a : ℕ) {b : ℕ} (hb : 0 < b) :
    value (a/b) ≤ value a / b := by
  rw [value,value,div_right_comm (a:ℝ)]
  exact div_le_div_of_nonneg_right (Fixed.floor_le a hb) scale_pos.le

lemma v_equal {a b : ℕ} (h : a ≤ b) : value a ≤ value b := Fixed.mono h

variable {ρ : ℝ → ℝ} (h : Dickman ρ)
include h

lemma j_values (n : ℕ) : value (jL n) ≤ cumulative ρ (value n) ∧
    cumulative ρ (value n) ≤ value (jH n) := by
  have hh := DickTable.eval h S_pos n
  rwa [jL,jH,value,value,value,div_le_iff₀' scale_pos,le_div_iff₀' scale_pos]

lemma m_values (n : ℕ) : value (mL n) ≤ moment (cumulative ρ) (value n) ∧
    moment (cumulative ρ) (value n) ≤ value (mH n) := by
  have hh := MTable.eval h S_pos n
  rwa [mL,mH,value,value,value,div_le_iff₀' scale_pos,le_div_iff₀' scale_pos]

lemma mval_sub (a b : ℕ) :
    value (mL (a-b)) ≤ moment (cumulative ρ) (value a-value b) := by
  apply (m_values h _).1.trans
  rw [value_sub_max]
  rcases le_total (value b) (value a) with h₁|h₁
  · rw [max_eq_left (sub_nonneg.mpr h₁)]
  · rw [max_eq_right (sub_nonpos.mpr h₁), Moment.zero h.profile (by norm_num : (0:ℝ)≤1/16)]
    exact Moment.nonneg h.profile _

lemma jval_neg (a b : ℕ) :
    cumulative ρ (value a-value b) ≤ value (jH (a-b)) :=
  (h.jmono (lower_sub a b)).trans (j_values h _).2

omit h in
lemma minus_arg {x : ℝ} (n : ℕ) (hx : x ≤ value n) :
    max x 0 ≤ value n := max_le hx (nonneg n)

end Ptwo.Early
