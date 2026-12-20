import Ptwo.Defs
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds

/-! The compact cosine-squared window and its exact Fourier transform.
The three sinc terms cover all removable singularities. -/
noncomputable section
open Filter MeasureTheory Real
open scoped BigOperators Topology ComplexConjugate
namespace Ptwo.Trig

def wave (t : ℝ) : ℂ := Complex.exp ((↑(2*π*t):ℂ)*Complex.I)

@[simp] lemma wave_zero : wave 0 = 1 := by simp [wave]

lemma wave_add (x y : ℝ) : wave (x+y) = wave x * wave y := by
  simp only [wave, mul_add, Complex.ofReal_add, add_mul, Complex.exp_add]

lemma wave_neg (x : ℝ) : wave (-x) = conj (wave x) := by
  simp [wave, ← Complex.exp_conj, map_ofNat]

lemma wave_sub (x y : ℝ) : wave (x-y) = wave x * conj (wave y) := by
  rw [sub_eq_add_neg, wave_add, wave_neg]

@[simp] lemma norm_wave (x : ℝ) : ‖wave x‖ = 1 := Complex.norm_exp_ofReal_mul_I _

@[fun_prop] lemma continuous_wave : Continuous wave := by unfold wave; fun_prop

private lemma cos_zero_boundary {x : ℝ} (hx : |x| = 1) : Real.cos (π*x/2)^2 = 0 := by
  have he := abs_eq (a := x) (by norm_num : (0:ℝ) ≤ 1)
  rcases he.mp hx with hx|hx <;> rw [hx] <;> simp [neg_div, Real.cos_pi_div_two]

lemma continuous_W : Continuous W := by
  unfold W
  apply Continuous.if_le (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
  exact fun _ h ↦ cos_zero_boundary h

lemma W_zero {x : ℝ} (h : 1 ≤ |x|) : W x = 0 := by
  unfold W
  split
  · rename_i hx
    exact cos_zero_boundary (le_antisymm hx h)
  · rfl

lemma W_support {x : ℝ} (h : W x ≠ 0) : -1 < x ∧ x < 1 :=
  abs_lt.mp (lt_of_not_ge (h ∘ W_zero))

lemma compact_W : HasCompactSupport W := by
  apply HasCompactSupport.intro (K := Set.Icc (-1) 1) isCompact_Icc
  intro x hx
  by_contra hne
  exact hx ⟨(W_support hne).1.le, (W_support hne).2.le⟩

lemma W_nonneg (x : ℝ) : 0 ≤ W x := by unfold W; split <;> positivity

def hat (u : ℝ) : ℝ :=
  Real.sinc (2*π*u) + Real.sinc (2*π*u+π)/2 + Real.sinc (2*π*u-π)/2

lemma sinc_pi : Real.sinc π = 0 := by
  rw [Real.sinc_of_ne_zero pi_pos.ne', Real.sin_pi, zero_div]

@[simp] lemma hat_zero : hat 0 = 1 := by simp [hat,sinc_pi]

lemma hat_half : hat (1/2) = 1/2 := by
  rw [hat, show 2*π*(1/2) = π by ring, sub_self, ← two_mul,
    sinc_pi, Real.sinc_of_ne_zero (by positivity), Real.sin_two_pi, Real.sinc_zero]
  ring

@[simp] lemma hat_neg (u : ℝ) : hat (-u) = hat u := by
  rw [hat,hat, mul_neg, show -(2*π*u) + π = -(2*π*u-π) by ring,
    show -(2*π*u) - π = -(2*π*u+π) by ring]
  simp only [Real.sinc_neg]
  ring

private lemma integral_exp (r : ℝ) :
    (∫ x : ℝ in (-1)..1, Complex.exp ((↑(r*x):ℂ)*Complex.I)) =
      2 * (Real.sinc r:ℂ) := by
  by_cases hr : r = 0
  · simp [hr,intervalIntegral.integral_const,Complex.real_smul]; norm_num
  rw [intervalIntegral.integral_comp_mul_left
    (fun y : ℝ ↦ Complex.exp ((y:ℂ)*Complex.I)) hr, mul_neg, mul_one,
    integral_exp_mul_I_eq_sinc, Complex.real_smul, Complex.ofReal_inv]
  have hr' : (r:ℂ) ≠ 0 := by exact_mod_cast hr
  field_simp

private def osc (r x : ℝ) : ℂ := Complex.exp ((↑(r*x):ℂ)*Complex.I)

private lemma integral_osc (r : ℝ) :
    (∫ x : ℝ in (-1)..1, osc r x) = 2 * (Real.sinc r:ℂ) := integral_exp r

private lemma osc_add (r s x : ℝ) : osc (r+s) x = osc r x * osc s x := by
  simp only [osc, add_mul, Complex.ofReal_add, Complex.exp_add]

private lemma window_osc {x : ℝ} (hx : |x| ≤ 1) (u : ℝ) :
    (W x:ℂ) * wave (x*u) =
      (1/2:ℂ)*osc (2*π*u) x + (1/4:ℂ)*osc (2*π*u+π) x +
        (1/4:ℂ)*osc (2*π*u-π) x := by
  have hrel : wave (x*u) = osc (2*π*u) x := by
    unfold wave osc
    rw [show 2*π*(x*u) = (2*π*u)*x by ring]
  have hsum : osc π x + osc (-π) x = 2 * (Real.cos (π*x):ℂ) := by
    rw [osc, osc, neg_mul, Complex.ofReal_neg, Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg,
      Complex.sin_neg, Complex.ofReal_cos]
    ring
  simp only [W, hx, ↓reduceIte]
  rw [hrel, Real.cos_sq, show 2 * (π*x/2) = π*x by ring,
    sub_eq_add_neg, osc_add, osc_add]
  push_cast at hsum ⊢
  linear_combination -(1/4:ℂ) * osc (2*π*u) x * hsum

/-- Positive frequency convention. The transform is real and even. -/
theorem integral_window (u : ℝ) :
    (∫ x : ℝ, (W x:ℂ) * wave (x*u)) = (hat u:ℂ) := by
  have ho : ∀ r c, IntervalIntegrable (fun x ↦ c * osc r x) volume (-1) 1 := by
    intro r c
    apply Continuous.intervalIntegrable
    unfold osc
    fun_prop
  have hz : ∀ x : ℝ, x ∉ Set.Ioc (-1:ℝ) 1 → (W x:ℂ) * wave (x*u) = 0 := by
    intro x hx
    have hw : W x = 0 := by
      by_contra hs
      exact hx ⟨(W_support hs).1,(W_support hs).2.le⟩
    simp [hw]
  calc
    _ = ∫ x : ℝ in (-1)..1, ((1/2:ℂ)*osc (2*π*u) x + (1/4:ℂ)*osc (2*π*u+π) x +
        (1/4:ℂ)*osc (2*π*u-π) x) := by
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz,
        intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1)]
      apply setIntegral_congr_fun measurableSet_Ioc
      exact fun x hx ↦ window_osc (abs_le.mpr ⟨hx.1.le,hx.2⟩) u
    _ = _ := by
      rw [intervalIntegral.integral_add ((ho _ _).add (ho _ _)) (ho _ _),
        intervalIntegral.integral_add (ho _ _) (ho _ _)]
      simp only [intervalIntegral.integral_const_mul, integral_osc, hat]
      push_cast
      ring

lemma integral_W : (∫ x : ℝ, W x) = 1 := by
  have h := integral_window 0
  simpa [integral_complex_ofReal] using h

lemma hat_le (u : ℝ) : |hat u| ≤ 1 := by
  have h := norm_integral_le_integral_norm (μ := volume) (fun x : ℝ ↦ (W x:ℂ) * wave (x*u))
  rw [integral_window] at h
  simpa only [norm_mul, norm_wave, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (W_nonneg _), integral_W] using h

lemma hat_equation (u : ℝ) :
    2*π*u*(1-4*u^2) * hat u = Real.sin (2*π*u) := by
  have h : ∀ r : ℝ, r * Real.sinc r = Real.sin r := by
    intro r
    by_cases hr : r = 0
    · simp [hr]
    rw [Real.sinc_of_ne_zero hr, mul_div_cancel₀ _ hr]
  have hp := h (2*π*u+π)
  have hm := h (2*π*u-π)
  rw [Real.sin_add_pi] at hp
  rw [Real.sin_sub_pi] at hm
  unfold hat
  linear_combination (1-4*u^2)*h (2*π*u) + (u*(1-2*u))*hp - (u*(1+2*u))*hm

end Ptwo.Trig
