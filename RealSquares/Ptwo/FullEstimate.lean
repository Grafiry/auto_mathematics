import Ptwo.FullPrimitive

/-!
# A common error estimate for positive powers

The sole summatory input is the unweighted estimate. All propagation
through the smooth penalty, including the lower endpoint, is internal.
-/

noncomputable section
open Real MeasureTheory
namespace Ptwo.Full

structure Approx (C : ℝ) : Prop where
  lo : 1.33258227 ≤ C
  hi : C ≤ 1.33258228
  bound : ∀ t : ℝ, 0 ≤ t → |raw (exp t) - (t+C)| ≤ 4 * decay t

variable {C k c r b : ℝ}

theorem approx_exists (h : RamareAkhilesh) : ∃ C, Approx C := by
  obtain ⟨C,hl,hu,hb⟩ := h
  refine ⟨C,hl,hu,fun t ht => ?_⟩
  have he := hb (exp t) (one_le_exp ht)
  rw [log_exp, ← exp_half] at he
  rwa [decay,neg_div,exp_neg,← div_eq_mul_inv]

theorem integral_error (ha : Approx C) (hk : 0 < k) (hc : 0 ≤ c) (hr : 0 ≤ r) :
    |(∫ t in (0:ℝ)..r, raw (exp t)*rate k c r t) -
      (∫ t in (0:ℝ)..r, (t+C)*rate k c r t)| ≤
    4 * ∫ t in (0:ℝ)..r, decay t * rate k c r t := by
  have h₁ := cumulative_int hc hr k
  have h₂ := main_int hc k r C
  rw [← intervalIntegral.integral_sub h₁ h₂, ← intervalIntegral.integral_const_mul]
  refine (intervalIntegral.abs_integral_le_integral_abs hr).trans ?_
  have h₃ : IntervalIntegrable
      (fun t => |raw (exp t)*rate k c r t - (t+C)*rate k c r t|) volume 0 r := by
    simpa only [Real.norm_eq_abs,Pi.sub_apply] using (h₁.sub h₂).norm
  have h₄ : Continuous (fun t => 4 * (decay t * rate k c r t)) :=
    (decay_cont.mul (rate_cont hc k r)).const_mul _
  refine intervalIntegral.integral_mono_on hr h₃ (h₄.intervalIntegrable _ _) fun t ht => ?_
  rw [← sub_mul, abs_mul, abs_of_nonneg (rate_nonneg hk.le hc r t), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (ha.bound t ht.1) (rate_nonneg hk.le hc r t)

theorem centered_error (ha : Approx C) (hk : 0 < k) (hc : 0 ≤ c) (hr : 0 ≤ r) :
    |F k c r - (mainTerm k c r C - mainPrimitive k c r C 0)| ≤
      4 * (decay r - loss k c r 0 + remainder k c r / 2) := by
  have hb : |raw (exp r) * kernel k c r r - (r+C) * kernel k c r r| ≤
      4 * (decay r * kernel k c r r) := by
    rw [← sub_mul, abs_mul, abs_of_nonneg (kernel_nonneg hc k r r), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (ha.bound r hr) (kernel_nonneg hc k r r)
  rw [← remainder_identity hc, ← main_identity hk hc, abel hc hr, add_sub_add_comm, mul_add]
  exact (abs_add_le _ _).trans (add_le_add hb (integral_error ha hk hc hr))

theorem master (ha : Approx C) (hk : 0 < k) (hc : 0 ≤ c) (hr : 0 ≤ r)
    (hb : |mainPrimitive k c r C 0| ≤ 4*loss k c r 0 + b) :
    |F k c r - mainTerm k c r C| ≤ 4 * decay r + 2*remainder k c r + b := by
  have h := centered_error ha hk hc hr
  rw [sub_sub_eq_add_sub,add_sub_right_comm] at h
  calc
    _ = |(F k c r-mainTerm k c r C + mainPrimitive k c r C 0) - mainPrimitive k c r C 0| := by
      rw [add_sub_cancel_right]
    _ ≤ _ := (abs_sub _ _).trans (by linarith only [h,hb])

theorem boundary (ha : Approx C) (hk : 0 < k) (hc : 0 ≤ c) (r : ℝ) (hb : 0 ≤ b)
    (hu : arg k c r 0 / k ≤ 4 * loss k c r 0 + b) :
    |mainPrimitive k c r C 0| ≤ 4 * loss k c r 0 + b := by
  have h₀ := arg_nonneg hc k r 0
  have hd := loss_nonneg hc k r 0
  have hp := denom_pos hc k r 0
  have hl : 0 ≤ log (1+arg k c r 0) / k :=
    div_nonneg (log_nonneg (le_add_of_nonneg_right h₀)) hk.le
  have hl' := div_le_div_of_nonneg_right (log_le_sub_one_of_pos hp) hk.le
  rw [add_sub_cancel_left] at hl'
  rw [mainPrimitive,zero_add]
  apply abs_le.mpr
  constructor
  · linarith only [hu,hl',mul_nonneg (show 0 ≤ C by linarith only [ha.lo]) hd]
  · linarith only [hb,hl,mul_le_mul_of_nonneg_right
      (show C ≤ 4 by linarith only [ha.hi]) hd]

theorem boundary_small (ha : Approx C) (hk : 0 < k) (hc : 0 ≤ c) (hr : 0 ≤ r)
    (hs : 1+c ≤ 4*k) : |mainPrimitive k c r C 0| ≤ 4 * loss k c r 0 + 0 := by
  apply boundary ha hk hc _ le_rfl
  have hl : arg k c r 0 ≤ c := mul_le_of_le_one_right hc
    (exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hk.le (by linarith)))
  have hp := denom_pos hc k r 0
  have h₀ := arg_nonneg hc k r 0
  rw [add_zero,loss_eq hc]
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_right (by linarith only [hs,hl] :
    1 + arg k c r 0 ≤ 4*k) h₀]

end Ptwo.Full
