import Ptwo.FullAbel

/-!
# Main term and propagated cumulative error

Two elementary antiderivatives separate the main term and transform
the weighted Ramaré–Akhilesh error. The negative boundary correction
at zero is retained in the error bound.
-/

noncomputable section
open Real MeasureTheory
namespace Ptwo.Full

def mainPrimitive (k c r C t : ℝ) :=
  (t+C) * loss k c r t - log (1 + arg k c r t)/k

def mainTerm (k c r C : ℝ) := r+C - log (1+c)/k

def remainder (k c r : ℝ) := ∫ t in (0:ℝ)..r, decay t * loss k c r t

variable {k c r t : ℝ}

theorem d_log (hk : 0 < k) (hc : 0 ≤ c) (r t : ℝ) :
    HasDerivAt (fun s => log (1 + arg k c r s)/k) (loss k c r t) t := by
  have he := (((d_arg k c r t).const_add 1).log (denom_pos hc k r t).ne').div_const k
  have hd := denom_pos hc k r t
  rw [loss_eq hc,show arg k c r t / (1 + arg k c r t) =
    (k * arg k c r t / (1 + arg k c r t))/k by field_simp]
  exact he

theorem d_main (hk : 0 < k) (hc : 0 ≤ c) (r C t : ℝ) :
    HasDerivAt (mainPrimitive k c r C) ((t+C) * rate k c r t) t := by
  have he := (((hasDerivAt_id' t).add_const C).mul (d_loss hc k r t)).sub (d_log hk hc r t)
  rw [one_mul,add_sub_cancel_left] at he
  exact he

theorem main_int (hc : 0 ≤ c) (k r C : ℝ) :
    IntervalIntegrable (fun t => (t+C)*rate k c r t) volume 0 r :=
  ((continuous_id.add continuous_const).mul (rate_cont hc k r)).intervalIntegrable _ _

theorem main_identity (hk : 0 < k) (hc : 0 ≤ c) (r C : ℝ) :
    (r+C) * kernel k c r r + (∫ t in (0:ℝ)..r, (t+C) * rate k c r t) =
      mainTerm k c r C - mainPrimitive k c r C 0 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => d_main hk hc r C t) (main_int hc k r C)]
  have he : arg k c r r = c := by simp [arg]
  rw [mainPrimitive,he,loss,mainTerm]
  ring

theorem d_remainder (hc : 0 ≤ c) (k r t : ℝ) :
    HasDerivAt (fun s => decay s * loss k c r s)
      (decay t * rate k c r t - decay t*loss k c r t/2) t := by
  have he := (d_decay t).mul (d_loss hc k r t)
  rw [show decay t * rate k c r t - decay t*loss k c r t/2 =
    -(decay t)/2 * loss k c r t + decay t * rate k c r t by ring]
  exact he

theorem remainder_identity (hc : 0 ≤ c) (k r : ℝ) :
    decay r * kernel k c r r + (∫ t in (0:ℝ)..r, decay t * rate k c r t) =
      decay r - loss k c r 0 + remainder k c r / 2 := by
  have h₁ : IntervalIntegrable (fun t => decay t * rate k c r t) volume 0 r :=
    (decay_cont.mul (rate_cont hc k r)).intervalIntegrable (μ:=volume) 0 r
  have h₂ : IntervalIntegrable (fun t => decay t * loss k c r t / 2) volume 0 r :=
    ((decay_cont.mul (loss_cont hc k r)).div_const 2).intervalIntegrable (μ:=volume) 0 r
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => d_remainder hc k r t) (h₁.sub h₂)
  rw [intervalIntegral.integral_sub h₁ h₂,intervalIntegral.integral_div,
    show decay 0 = 1 by simp [decay],one_mul] at he
  unfold remainder
  unfold loss at *
  linarith only [he]

end Ptwo.Full
