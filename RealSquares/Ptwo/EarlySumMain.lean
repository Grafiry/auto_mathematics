import Ptwo.EarlySumLog
import Ptwo.SmallMarksTotal

/-!
# The exact main term and the amount available for later marks

The reciprocal part telescopes in the Mertens coordinate. The
logarithmic part differs from the reciprocal prime sum by at most
the elementary sum over all intervening integers.
-/

noncomputable section
open Real Finset
namespace Ptwo.Early
open Calc Fixed

variable {v : Run} {x Z : ℝ} (h : Valid v x Z)
include h

theorem mark_differences (f : ℝ → ℝ) :
    ∑ p ∈ Repeat.marks x Z, (f (right p)-f (T p)) =
      f (T (Repeat.cutoff x))-f (T Z) := by
  rw [Repeat.marks,sum_sdiff_eq_sub (below_mono h.rangeZ),
    SmallMarks.cells f h.cut_pos.le,SmallMarks.cells f h.zp.le]
  ring

theorem mark_inverse_error :
    ∑ p ∈ Repeat.marks x Z, 1/(2*p*((p:ℝ)-1)) ≤ 1/(2*(Z-1)) := by
  have hz : 0 < Z-1 := by linarith only [h.zp]
  have hc : Pack.Cells (Repeat.marks x Z) (fun p => (p:ℝ)-1) (fun p => (p:ℝ))
      (Z-1) (Repeat.cutoff x) := by
    refine ⟨(sub_le_self _ zero_le_one).trans h.rangeZ,?_,?_,?_,?_⟩
    · exact fun _ hp => sub_le_sub_right (Repeat.mem_marks.mp hp).2.1 _
    · exact fun _ hp => (Repeat.mem_marks.mp hp).2.2.le
    · exact fun _ _ => sub_le_self _ zero_le_one
    · intro p _ q _ hpq
      rw [le_sub_iff_add_le]
      exact_mod_cast hpq
  let f (t : ℝ) := -(1/(2*t))
  have hm : MonotoneOn f (Set.Icc (Z-1) (Repeat.cutoff x)) :=
    fun _ ha _ _ hab => neg_le_neg (one_div_le_one_div_of_le
      (mul_pos (by norm_num) (hz.trans_le ha.1)) (mul_le_mul_of_nonneg_left hab (by norm_num)))
  have ht : 0 < Repeat.cutoff x := by linarith only [h.cut_pos]
  refine le_trans (Pack.primitive hc hm ?_) ?_
  · intro p hp
    have hp₁ := sub_pos.mpr (prime_gt (Repeat.mem_marks.mp hp).1)
    have hp₀ := zero_lt_one.trans (prime_gt (Repeat.mem_marks.mp hp).1)
    exact le_of_eq (by unfold f; field_simp; ring)
  · unfold f
    linarith only [show 0 ≤ 1/(2*Repeat.cutoff x) by positivity]

theorem reciprocal_lower (hr : Rosser23) (ha : AxlerProduct) :
    log (0.34999/value v.amax) - 1/(2*((v.pmin:ℝ)-1)) ≤
      ∑ p ∈ Repeat.marks x Z, 1/(p:ℝ) := by
  have hh : log (T (Repeat.cutoff x)) - log (T Z) ≤
      (∑ p ∈ Repeat.marks x Z, 1/(p:ℝ)) + 1/(2*(Z-1)) := by
    rw [← mark_differences h log]
    refine (sum_le_sum fun p hp => log_factor_upper (Repeat.mem_marks.mp hp).1).trans ?_
    rw [sum_add_distrib]
    exact add_le_add le_rfl (mark_inverse_error h)
  have hZ := T_pos Z
  have hC := T_pos (Repeat.cutoff x)
  have hL := h.hlpos
  have h₁ : 0 < value v.amax := (div_pos hZ hL).trans_le h.hi
  have h₂ : 0.34999/value v.amax ≤ T (Repeat.cutoff x)/T Z := by
    conv_rhs => rw [← div_div_div_cancel_right₀ hL.ne']
    exact div_le_div₀ (div_pos hC hL).le (h.end_ge hr ha) (div_pos hZ hL) h.hi
  have h₃ := Real.log_le_log (by positivity) h₂
  rw [log_div hC.ne' hZ.ne'] at h₃
  have h₄ := one_div_le_one_div_of_le (mul_pos (by norm_num : (0:ℝ)<2)
    (sub_pos.mpr h.pmin_gt)) (mul_le_mul_of_nonneg_left (sub_le_sub_right h.Zmin 1)
      (by norm_num))
  linarith only [hh,h₃,h₄]

theorem reciprocal_exact :
    ∑ p ∈ Repeat.marks x Z, (1/Pack.l (L x) p)/(p:ℝ) =
      L x/T Z - L x/T (Repeat.cutoff x) := by
  have hh := mark_differences h (fun t => -(L x/t))
  rw [neg_sub_neg] at hh
  refine Eq.trans ?_ hh
  refine sum_congr rfl fun p hp => ?_
  have hT := T_pos p
  have hpp := prime_gt (Repeat.mem_marks.mp hp).1
  have hp₀ := zero_lt_one.trans hpp
  have hp₁ := sub_pos.mpr hpp
  rw [Pack.l,one_div,inv_div,neg_sub_neg,right,factor]
  field_simp
  ring

theorem main_bound (hr : Rosser23) (ha : AxlerProduct) :
    ∑ p ∈ Repeat.marks x Z, eg⁻¹ * (1/Pack.l (L x) p-1)/p ≤ L x * V Z - reserve v := by
  have hc := T_pos (Repeat.cutoff x)
  have hl := h.hlpos
  have he := one_div_le_one_div_of_le (div_pos hc hl) (h.end_le hr ha)
  rw [one_div (T (Repeat.cutoff x)/L x),inv_div] at he
  have hlow := reciprocal_lower h hr ha
  calc
    _ = eg⁻¹ * ((L x/T Z - L x/T (Repeat.cutoff x)) -
        ∑ p ∈ Repeat.marks x Z, 1/(p:ℝ)) := by
      rw [← reciprocal_exact h, ← sum_sub_distrib,mul_sum]
      exact sum_congr rfl fun p _ => by ring
    _ ≤ eg⁻¹ * (L x/T Z - (1/value (endPt v) + log (0.34999/value v.amax) -
        1/(2*((v.pmin:ℝ)-1)))) :=
      mul_le_mul_of_nonneg_left (by linarith only [he,hlow]) (inv_nonneg.mpr eg_pos.le)
    _ = _ := by
      rw [V,reserve,mul_inv_rev]
      ring

end Ptwo.Early
