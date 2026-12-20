import Ptwo.TrigMass

/-! Direct finite-difference bounds for the smooth Fourier amplitude.
Using the whole transform near zero avoids division at its removable
singularities. -/
noncomputable section
open Filter MeasureTheory Real
open scoped BigOperators
namespace Ptwo.Bil
open Trig

private lemma hat_cos (u : ℝ) :
    hat u = ∫ t : ℝ, W t * Real.cos (2*π*(t*u)) := by
  let f : ℝ → ℂ := fun t ↦ (W t:ℂ) * wave (t*u)
  have hco : HasCompactSupport (fun x ↦ (W x:ℂ)) :=
    compact_W.comp_left (g := Complex.ofReal) Complex.ofReal_zero
  have hi : Integrable f := ((Complex.continuous_ofReal.comp continuous_W).mul
    (continuous_wave.comp (show Continuous (fun x : ℝ ↦ x*u) by fun_prop))).integrable_of_hasCompactSupport
      hco.mul_right
  have h : ∫ t : ℝ, (f t).re = (∫ t : ℝ, f t).re := integral_re hi
  unfold f at h
  rw [integral_window, Complex.ofReal_re] at h
  simpa only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    wave,Complex.exp_ofReal_mul_I_re,zero_mul,sub_zero] using h.symm

lemma hat_lipschitz (y z : ℝ) : |hat y - hat z| ≤ 2*π*|y-z| := by
  have hi (u : ℝ) : Integrable (fun t : ℝ ↦ W t * Real.cos (2*π*(t*u))) :=
    (continuous_W.mul (show Continuous (fun t ↦ Real.cos (2*π*(t*u))) by fun_prop)).integrable_of_hasCompactSupport
      compact_W.mul_right
  have hW : Integrable W := continuous_W.integrable_of_hasCompactSupport compact_W
  rw [hat_cos y,hat_cos z,← integral_sub (hi y) (hi z),← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (hW.mul_const (2*π*|y-z|)) ?_).trans_eq ?_
  · apply Eventually.of_forall
    intro t
    rw [Real.norm_eq_abs,← mul_sub,abs_mul,abs_of_nonneg (W_nonneg _)]
    by_cases ht : W t = 0
    · simp [ht]
    apply mul_le_mul_of_nonneg_left _ (W_nonneg _)
    refine (Real.abs_cos_sub_cos_le _ _).trans ?_
    rw [show 2*π*(t*y)-2*π*(t*z) = t*(2*π*(y-z)) by ring,
      abs_mul,abs_mul,abs_of_pos (show 0 < 2*π by positivity)]
    have h := (abs_lt.mpr (W_support ht)).le
    exact mul_le_of_le_one_left (by positivity) h
  · rw [integral_mul_const,integral_W,one_mul]

def carrier (y : ℝ) := y * hat y

private lemma carrier_large {y : ℝ} (hy : 1 ≤ y) :
    2*π*y^2*|carrier y| ≤ 1/3 := by
  have hy' := zero_lt_one.trans_le hy
  rw [carrier,abs_mul,abs_of_pos hy']
  calc
    _ = 2*π*(y^3*|hat y|) := by ring
    _ ≤ 2*π*(1/(6*π)) := mul_le_mul_of_nonneg_left (hat_large hy) (by positivity)
    _ = _ := by field_simp; norm_num

private lemma carrier_equation (y : ℝ) :
    2*π*(4*y^2-1)*carrier y = -Real.sin (2*π*y) := by
  unfold carrier
  rw [← hat_equation]
  ring

private lemma auxiliary {y z : ℝ} (hy : 1 ≤ y) (hyz : y ≤ z) :
    2*π*y^2 + 4*(z+y)/3 ≤ 2*π*(4*z^2-1) := by
  have hy0 := zero_lt_one.trans_le hy
  have hz := hy.trans hyz
  have h₁ : y^2 ≤ z^2 := pow_le_pow_left₀ hy0.le hyz _
  have h₂ : z+y ≤ 2*z^2 := by nlinarith
  have h₃ : 3*z^2 ≤ 4*z^2-1 := by nlinarith
  have hp : (1:ℝ) ≤ π := by linarith [Real.pi_gt_d2]
  linarith [mul_le_mul_of_nonneg_left h₁ pi_pos.le, mul_le_mul_of_nonneg_left h₃ pi_pos.le,
    mul_le_mul_of_nonneg_right hp (sq_nonneg z),sq_nonneg z]

lemma carrier_lipschitz_large {y z : ℝ} (hy : 1 ≤ y) (hyz : y ≤ z) :
    y^2 * |carrier y - carrier z| ≤ z-y := by
  let D (t : ℝ) := 2*π*(4*t^2-1)
  have hz := hy.trans hyz
  have hz0 : 0 < D z := mul_pos (by positivity) (by nlinarith)
  have hgap : 0 ≤ z-y := sub_nonneg.mpr hyz
  have hsum : 0 ≤ z+y := by linarith
  have hid : D z*(carrier y-carrier z) =
      Real.sin (2*π*z) - Real.sin (2*π*y) + 2*π*4*(z-y)*(z+y)*carrier y := by
    unfold D
    linear_combination carrier_equation y - carrier_equation z
  have hsin : |Real.sin (2*π*z) - Real.sin (2*π*y)| ≤ 2*π*(z-y) := by
    refine (Real.abs_sin_sub_sin_le _ _).trans_eq ?_
    rw [← mul_sub,abs_of_nonneg (mul_nonneg (by positivity) hgap)]
  apply (mul_le_mul_iff_right₀ hz0).mp
  calc
    _ = y^2 * |D z*(carrier y-carrier z)| := by rw [abs_mul,abs_of_pos hz0]; ring
    _ ≤ y^2 * (2*π*(z-y) + 2*π*4*(z-y)*(z+y)*|carrier y|) := by
      rw [hid]
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      refine (abs_add_le _ _).trans (add_le_add hsin ?_)
      rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*π*4*(z-y)*(z+y))]
    _ = (z-y)*(2*π*y^2 + 4*(z+y)*(2*π*y^2*|carrier y|)) := by ring
    _ ≤ (z-y)*(2*π*y^2 + 4*(z+y)*(1/3)) := by
      gcongr
      exact carrier_large hy
    _ ≤ _ := by
      rw [mul_comm (D z)]
      apply mul_le_mul_of_nonneg_left _ hgap
      exact le_trans (le_of_eq (by ring)) (auxiliary hy hyz)

lemma carrier_lipschitz_small {y z : ℝ} (hy : 0 ≤ y) (hy' : y ≤ 1) (hyz : y ≤ z) :
    |carrier y - carrier z| ≤ 8 * (z-y) := by
  have hgap := sub_nonneg.mpr hyz
  rw [show carrier y - carrier z = y*(hat y - hat z) - (z-y)*hat z by unfold carrier;ring]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg hy,abs_of_nonneg hgap]
  have hl := hat_lipschitz y z
  rw [abs_sub_comm y z,abs_of_nonneg hgap] at hl
  have hπ : 2*π ≤ 7 := by linarith [Real.pi_lt_d2]
  linarith [mul_le_of_le_one_left (abs_nonneg (hat y - hat z)) hy',
    mul_le_of_le_one_right hgap (hat_le z),mul_le_mul_of_nonneg_right hπ hgap]

end Ptwo.Bil
