import Ptwo.FullEstimate

/-!
# Explicit remaining integrals

For k = 3 the negative quadratic term in u/(1+u) saves enough to use
a single error coefficient 5 through c = 1.55. For k = 1/2 the
remaining exponential after multiplication by exp(−t/2) is constant.
-/

noncomputable section
open Real MeasureTheory
namespace Ptwo.Full

def cubicError (c : ℝ) := 4 * (1+c/5-c^2/(11*(1+c)))

variable {k c r t : ℝ}

theorem decay_pos (t : ℝ) : 0 < decay t := exp_pos _

theorem loss_le (hc : 0 ≤ c) (k r t : ℝ) : loss k c r t ≤ arg k c r t := by
  rw [loss_eq hc]
  have hu := arg_nonneg hc k r t
  exact div_le_self hu (le_add_of_nonneg_right hu)

theorem half_integral (hc : 0 ≤ c) (hr : 0 ≤ r) :
    remainder (1/2) c r ≤ r * (c * decay r) := by
  have h : Continuous (fun t => decay t * loss (1/2) c r t) :=
    decay_cont.mul (loss_cont hc _ _)
  calc
    _ ≤ ∫ _t in (0:ℝ)..r, c * decay r := by
      refine intervalIntegral.integral_mono_on hr (h.intervalIntegrable _ _)
        (continuous_const.intervalIntegrable _ _) fun t _ => ?_
      refine (mul_le_mul_of_nonneg_left (loss_le hc _ _ _) (decay_pos _).le).trans_eq ?_
      rw [arg,decay,decay,mul_left_comm,← exp_add]
      congr 2
      ring
    _ = _ := by rw [intervalIntegral.integral_const,smul_eq_mul,sub_zero]

private theorem loss_cubic (hc : 0 ≤ c) (ht : t ≤ r) :
    loss 3 c r t ≤ arg 3 c r t - (arg 3 c r t)^2/(1+c) := by
  have h₁ := denom_pos hc 3 r t
  have hu : arg 3 c r t ≤ c := mul_le_of_le_one_right hc
    (exp_le_one_iff.mpr (by linarith only [ht]))
  have h₂ := div_le_div_of_nonneg_left (sq_nonneg (arg 3 c r t)) h₁
    (add_le_add le_rfl hu)
  rw [loss_eq hc]
  refine le_trans ?_ (sub_le_sub_left h₂ _)
  exact le_of_eq (by field_simp; ring)

private def envelope (c r t : ℝ) :=
  c * exp (5/2*(t-r)) - c^2/(1+c) * exp (11/2*(t-r))

private theorem decayed_loss (hc : 0 ≤ c) (ht : t ≤ r) :
    decay t * loss 3 c r t ≤ decay r * envelope c r t := by
  refine (mul_le_mul_of_nonneg_left (loss_cubic hc ht) (decay_pos _).le).trans_eq ?_
  have h₁ : exp (-t/2) * exp (3*(t-r)) = exp (-r/2) * exp (5/2*(t-r)) := by
    rw [← exp_add,← exp_add]
    congr 1
    ring
  have h₂ : exp (-t/2) * exp (3*(t-r))^2 = exp (-r/2) * exp (11/2*(t-r)) := by
    rw [sq,← exp_add,← exp_add,← exp_add]
    congr 1
    ring
  unfold decay arg envelope
  calc
    _ = c * (exp (-t/2) * exp (3*(t-r))) -
        c^2/(1+c)*(exp (-t/2)*exp (3*(t-r))^2) := by ring
    _ = _ := by rw [h₁,h₂]; ring

private theorem integral_exp {b : ℝ} (hb : 0 < b) (r : ℝ) :
    (∫ t in (0:ℝ)..r, exp (b*(t-r))) = (1-exp (b*(0-r)))/b := by
  have hd (t : ℝ) : HasDerivAt (fun x => exp (b*(x-r))/b) (exp (b*(t-r))) t := by
    have he := (((hasDerivAt_id' t).sub_const r).const_mul b).exp.div_const b
    rw [mul_one, mul_div_cancel_right₀ _ hb.ne'] at he
    exact he
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    ((show Continuous (fun t => exp (b*(t-r))) by fun_prop).intervalIntegrable _ _)]
  rw [sub_self,mul_zero,exp_zero,sub_div]

private theorem envelope_integral (hc : 0 ≤ c) (hr : 0 ≤ r) :
    (∫ t in (0:ℝ)..r, envelope c r t) ≤ 2*c/5-2*c^2/(11*(1+c)) := by
  have h₁ : Continuous (fun t => c * exp (5/2*(t-r))) := by fun_prop
  have h₂ : Continuous (fun t => c^2/(1+c) * exp (11/2*(t-r))) := by fun_prop
  unfold envelope
  rw [intervalIntegral.integral_sub (h₁.intervalIntegrable _ _) (h₂.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    integral_exp (by norm_num : (0:ℝ) < 5/2),integral_exp (by norm_num : (0:ℝ) < 11/2)]
  have hcoef : c^2/(1+c) ≤ c := (div_le_iff₀ (by positivity)).mpr (by nlinarith)
  have hexp := exp_le_exp.mpr (by linarith only [hr] :
    11/2*(0-r) ≤ 5/2*(0-r))
  have hm := mul_le_mul hcoef hexp (exp_nonneg _) hc
  have hn := mul_nonneg hc (exp_nonneg (5/2*(0-r)))
  rw [show 2*c^2/(11*(1+c)) = (2/11)*(c^2/(1+c)) by field_simp]
  linarith only [hm,hn]

theorem cubic_integral (hc : 0 ≤ c) (hr : 0 ≤ r) :
    remainder 3 c r ≤ decay r * (2*c/5-2*c^2/(11*(1+c))) := by
  have h₁ : Continuous (fun t => decay t * loss 3 c r t) := decay_cont.mul (loss_cont hc _ _)
  have h₂ : Continuous (fun t => decay r * envelope c r t) := by unfold envelope; fun_prop
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (envelope_integral hc hr) (decay_pos r).le)
  rw [← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_mono_on hr (h₁.intervalIntegrable _ _)
    (h₂.intervalIntegrable _ _) (fun t ht => decayed_loss hc ht.2)

theorem cubicError_le (hc : 0 ≤ c) (hc' : c ≤ 1.55) : cubicError c ≤ 5 := by
  unfold cubicError
  field_simp
  nlinarith

end Ptwo.Full
