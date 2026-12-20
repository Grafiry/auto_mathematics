import Ptwo.FullSupport
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! Elementary derivatives used for logarithmic partial summation. -/

noncomputable section
open Real MeasureTheory
namespace Ptwo.Full

def arg (k c r t : ℝ) := c * exp (k*(t-r))
def loss (k c r t : ℝ) := 1 - kernel k c r t
def rate (k c r t : ℝ) := k * arg k c r t / (1 + arg k c r t)^2
def decay (t : ℝ) := exp (-t/2)

variable {k c r t : ℝ}

theorem arg_nonneg (hc : 0 ≤ c) (k r t : ℝ) : 0 ≤ arg k c r t := by
  unfold arg; positivity

theorem denom_pos (hc : 0 ≤ c) (k r t : ℝ) : 0 < 1 + arg k c r t :=
  add_pos_of_pos_of_nonneg one_pos (arg_nonneg hc _ _ _)

theorem kernel_nonneg (hc : 0 ≤ c) (k r t : ℝ) : 0 ≤ kernel k c r t := by
  unfold kernel; positivity

theorem loss_eq (hc : 0 ≤ c) (k r t : ℝ) :
    loss k c r t = arg k c r t / (1 + arg k c r t) := by
  have := denom_pos hc k r t
  change 1 - 1/(1+arg k c r t) = _
  field_simp
  ring

theorem loss_nonneg (hc : 0 ≤ c) (k r t : ℝ) : 0 ≤ loss k c r t := by
  rw [loss_eq hc]
  exact div_nonneg (arg_nonneg hc _ _ _) (denom_pos hc _ _ _).le

theorem rate_nonneg (hk : 0 ≤ k) (hc : 0 ≤ c) (r t : ℝ) : 0 ≤ rate k c r t := by
  unfold rate arg
  positivity

theorem d_arg (k c r t : ℝ) : HasDerivAt (arg k c r) (k * arg k c r t) t := by
  rw [show k * arg k c r t = c * (exp (k*(t-r)) * (k*1)) by unfold arg; ring]
  exact (((hasDerivAt_id' t).sub_const r).const_mul k).exp.const_mul c

theorem d_kernel (hc : 0 ≤ c) (k r t : ℝ) :
    HasDerivAt (kernel k c r) (-(rate k c r t)) t := by
  have h := (hasDerivAt_const t (1:ℝ)).div ((d_arg k c r t).const_add 1)
    (denom_pos hc k r t).ne'
  simp only [zero_mul, one_mul, zero_sub, neg_div] at h
  exact h

theorem d_loss (hc : 0 ≤ c) (k r t : ℝ) :
    HasDerivAt (loss k c r) (rate k c r t) t := by
  have h := (d_kernel hc k r t).const_sub 1
  rwa [neg_neg] at h

theorem d_decay (t : ℝ) : HasDerivAt decay (-(decay t)/2) t := by
  rw [show -(decay t)/2 = exp (-t/2) * (-1/2) by unfold decay; ring]
  exact ((hasDerivAt_id' t).neg.div_const 2).exp

theorem rate_cont (hc : 0 ≤ c) (k r : ℝ) : Continuous (rate k c r) := by
  have ha : Continuous (arg k c r) := continuous_iff_continuousAt.mpr
    fun t => (d_arg k c r t).continuousAt
  exact (continuous_const.mul ha).div ((continuous_const.add ha).pow 2)
    (fun t => pow_ne_zero _ (denom_pos hc k r t).ne')

theorem loss_cont (hc : 0 ≤ c) (k r : ℝ) : Continuous (loss k c r) :=
  continuous_iff_continuousAt.mpr fun t => (d_loss hc k r t).continuousAt

theorem decay_cont : Continuous decay :=
  continuous_iff_continuousAt.mpr fun t => (d_decay t).continuousAt

theorem integral_rate (hc : 0 ≤ c) (k r s u : ℝ) :
    ∫ t in s..u, rate k c r t = kernel k c r s - kernel k c r u := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => d_loss hc k r t) ((rate_cont hc k r).intervalIntegrable s u)]
  unfold loss
  ring

end Ptwo.Full
