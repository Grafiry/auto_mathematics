import Ptwo.TrigBasic

/-! A uniform cubic bound proved by two derivative comparisons and a
polynomial positivity certificate. No finite trigonometric grid is needed. -/
noncomputable section
open Real
namespace Ptwo.Trig

private lemma cos_quartic {x : ℝ} (hx : 0 ≤ x) :
    Real.cos x ≤ 1 - x^2/2 + x^4/24 := by
  let f : ℝ → ℝ := fun t ↦ 1 - t^2/2 + t^4/24 - Real.cos t
  have hd (t : ℝ) : deriv f t = Real.sin t - (t - t^3/6) := by
    simp (disch := fun_prop) [f]
    ring
  have h : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0) (by unfold f; fun_prop)
      (by unfold f; fun_prop)
    intro t ht
    rw [interior_Ici, Set.mem_Ioi] at ht
    rw [hd]
    exact sub_nonneg.mpr (Real.sin_ge_sub_cube ht.le)
  have h0 : f 0 ≤ f x := h (by simp) hx hx
  simp only [f,Real.cos_zero] at h0
  linarith

lemma sin_quintic {x : ℝ} (hx : 0 ≤ x) :
    Real.sin x ≤ x - x^3/6 + x^5/120 := by
  let f : ℝ → ℝ := fun t ↦ t - t^3/6 + t^5/120 - Real.sin t
  have hd (t : ℝ) : deriv f t = (1 - t^2/2 + t^4/24) - Real.cos t := by
    simp (disch := fun_prop) [f]
    ring
  have h : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0) (by unfold f; fun_prop)
      (by unfold f; fun_prop)
    intro t ht
    rw [interior_Ici, Set.mem_Ioi] at ht
    rw [hd]
    exact sub_nonneg.mpr (cos_quartic ht.le)
  have h0 : f 0 ≤ f x := h (by simp) hx hx
  simp only [f,Real.sin_zero] at h0
  linarith

private lemma short_sine {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 0.42) :
    |Real.sin (π*z)| ≤ π*z*(1-1.48*z^2) := by
  have hp : π*z ≤ π := mul_le_of_le_one_right pi_pos.le (by linarith)
  rw [abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) hp)]
  refine (sin_quintic (by positivity)).trans ?_
  have hpi2 : 9.85 ≤ π^2 := by nlinarith [Real.pi_gt_d2]
  have hpi4 : π^4 ≤ 99 := by
    refine (pow_le_pow_left₀ pi_pos.le Real.pi_lt_d2.le 4).trans ?_
    norm_num
  have h : π^4*z^2 ≤ 99*(0.42:ℝ)^2 := by gcongr
  have h' : 1.48 ≤ π^2/6 - π^4*z^2/120 := by linarith
  linarith only [mul_le_mul_of_nonneg_left h' (show 0 ≤ π*z^3 by positivity)]

private lemma short_poly {z : ℝ} (hz : 0 ≤ z) :
    (1+z)^2*(1-1.48*z^2) ≤ 0.64*(2+z) := by
  have h : 0 ≤ 1.48*(z-0.32)^2*z*(z+2.64) + 2.829056*(z-0.312)^2 +
      0.005233664*z + 0.004608372736 := by positivity
  linarith only [h]

lemma sine_envelope {z : ℝ} (hz : 0 ≤ z) :
    (1+z)^2*|Real.sin (π*z)| ≤ 0.64*π*z*(2+z) := by
  by_cases hz' : z ≤ 0.42
  · calc
      _ ≤ (1+z)^2 * (π*z*(1-1.48*z^2)) :=
        mul_le_mul_of_nonneg_left (short_sine hz hz') (by positivity)
      _ = π*z*((1+z)^2*(1-1.48*z^2)) := by ring
      _ ≤ π*z*(0.64*(2+z)) := mul_le_mul_of_nonneg_left (short_poly hz) (by positivity)
      _ = _ := by ring
  · have h : (1+z)^2 ≤ 0.64 * 3.14 * z * (2+z) := by nlinarith
    calc
      _ ≤ (1+z)^2 := mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)
      _ ≤ _ := h.trans (by gcongr; exact Real.pi_gt_d2.le)

private lemma abs_equation {u : ℝ} (hu : 0 < u) :
    2*π*|1-4*u^2| * (u^3 * |hat u|) = u^2*|Real.sin (2*π*u)| := by
  rw [← hat_equation, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 2*π*u)]
  ring

lemma hat_large {u : ℝ} (hu : 1 ≤ u) : u^3 * |hat u| ≤ 1/(6*π) := by
  have hu' : 0 < u := by linarith
  have hden : 0 < 4*u^2-1 := by nlinarith
  have he := abs_equation hu'
  rw [abs_of_neg (show 1-4*u^2 < 0 by linarith), neg_sub] at he
  apply (mul_le_mul_iff_right₀ (show 0 < 2*π*(4*u^2-1) by positivity)).mp
  rw [he]
  calc
    _ ≤ u^2 := mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)
    _ ≤ (4*u^2-1)/3 := by nlinarith
    _ = _ := by field_simp; norm_num

private lemma hat_small {u : ℝ} (hu : 0 < u) (hu' : u < 1/2) :
    u^3 * |hat u| ≤ 1/16 := by
  have hden : 0 < 1-4*u^2 := by nlinarith
  have he := abs_equation hu
  rw [abs_of_pos hden] at he
  have hs : |Real.sin (2*π*u)| ≤ π*(1-2*u) := by
    rw [← Real.sin_pi_sub (2*π*u)]
    refine (Real.abs_sin_le_abs).trans ?_
    rw [show π - 2*π*u = π*(1-2*u) by ring]
    exact le_of_eq (abs_of_nonneg (mul_nonneg pi_pos.le (by linarith)))
  apply (mul_le_mul_iff_right₀ (show 0 < 2*π*(1-4*u^2) by positivity)).mp
  rw [he]
  refine (mul_le_mul_of_nonneg_left hs (sq_nonneg u)).trans ?_
  have h : 0 ≤ π * (1-2*u)^2 * (1 + 4*u) := by positivity
  linarith only [h]

private lemma hat_middle {u : ℝ} (hu : 1/2 < u) :
    u^3 * |hat u| ≤ 0.08 := by
  have hu' : 0 < u := by linarith
  have hden : 0 < 4*u^2-1 := by nlinarith
  have he := abs_equation hu'
  rw [abs_of_neg (show 1-4*u^2 < 0 by linarith), neg_sub] at he
  have henv := sine_envelope (show 0 ≤ 2*u-1 by linarith)
  rw [show π*(2*u-1) = 2*π*u - π by ring, Real.sin_sub_pi, abs_neg] at henv
  apply (mul_le_mul_iff_right₀ (show 0 < 2*π*(4*u^2-1) by positivity)).mp
  rw [he]
  linarith only [henv]

theorem hat_cubic_pos {u : ℝ} (hu : 0 < u) : u^3 * |hat u| ≤ 0.08 := by
  rcases lt_trichotomy u (1/2) with h|h|h
  · exact (hat_small hu h).trans (by norm_num)
  · rw [h,hat_half]; norm_num
  · exact hat_middle h

theorem hat_cubic (u : ℝ) : |u|^3 * |hat u| ≤ 0.08 := by
  rcases lt_trichotomy u 0 with h|h|h
  · simpa only [abs_of_neg h,hat_neg] using
      (show |u|^3 * |hat (-u)| ≤ 0.08 from
        (by rw [abs_of_neg h]; exact hat_cubic_pos (neg_pos.mpr h)))
  · rw [h]; norm_num
  · rw [abs_of_pos h]; exact hat_cubic_pos h

end Ptwo.Trig
