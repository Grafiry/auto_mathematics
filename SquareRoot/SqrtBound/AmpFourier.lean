import SqrtBound.AmplitudeDefs
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier

/-!
# Fourier inversion in the logarithmic coordinate

For a window ψ, the function t ↦ ψ(exp t) exp(t/2) is smooth and
compactly supported. Its Fourier transform is integrable and gives one
common spectral weight for all positive saddle points.
-/

noncomputable section
open MeasureTheory
open scoped FourierTransform SchwartzMap ContDiff
namespace RootSieve.Amp

def profile (ψ : ℝ → ℝ) (t : ℝ) : ℂ :=
  ((ψ (Real.exp t) * Real.exp (t/2) : ℝ) : ℂ)

theorem profile_smooth {ψ : ℝ → ℝ} (hψ : Window ψ) : ContDiff ℝ ∞ (profile ψ) := by
  have h : ContDiff ℝ ∞ (fun t : ℝ => ψ (Real.exp t) * Real.exp (t/2)) :=
    (hψ.smooth.comp Real.contDiff_exp).mul ((contDiff_id.div_const (2:ℝ)).exp)
  exact Complex.ofRealCLM.contDiff.comp h

theorem profile_compact {ψ : ℝ → ℝ} (hψ : Window ψ) : HasCompactSupport (profile ψ) := by
  refine HasCompactSupport.intro
    (isCompact_Icc (a:=Real.log (1/2)) (b:=Real.log 3)) fun t ht => ?_
  have h : Real.exp t ∉ Set.Icc (1/2:ℝ) 3 := by
    rintro ⟨hl, hu⟩
    apply ht
    rw [← Real.log_exp t]
    exact ⟨Real.log_le_log (by norm_num) hl, Real.log_le_log (Real.exp_pos _) hu⟩
  simp [profile, hψ.supp _ h]

structure Spectrum (ψ : ℝ → ℝ) where
  g : ℝ → ℂ
  integrable : Integrable g
  repr : ∀ y : ℝ, 0 < y →
    ((ψ y * Real.sqrt y : ℝ) : ℂ) = ∫ t : ℝ, g t * wave (t * Real.log y)

private theorem invert (f : 𝓢(ℝ, ℂ)) (x : ℝ) :
    f x = ∫ t : ℝ, 𝓕 f t * wave (t*x) := by
  calc
    _ = 𝓕⁻ (𝓕 f) x := by rw [FourierTransform.fourierInv_fourier_eq]
    _ = _ := by
      rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq']
      refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
      dsimp only
      rw [Real.inner_apply, smul_eq_mul, mul_comm, wave]

theorem spectrum_exists {ψ : ℝ → ℝ} (hψ : Window ψ) : Nonempty (Spectrum ψ) := by
  let f := (profile_compact hψ).toSchwartzMap (profile_smooth hψ)
  let G : 𝓢(ℝ, ℂ) := 𝓕 f
  refine ⟨⟨G, G.integrable, fun y hy => ?_⟩⟩
  rw [← invert f]
  change _ = profile ψ (Real.log y)
  rw [profile, Real.exp_half, Real.exp_log hy]

theorem integrable_mode {ψ : ℝ → ℝ} (S : Spectrum ψ) (v : ℝ) :
    Integrable (fun t => S.g t * wave (t*v)) := by
  refine S.integrable.mul_bdd (c:=1) ?_
    (Filter.Eventually.of_forall fun t => (norm_wave (t*v)).le)
  exact (show Continuous (fun t => wave (t*v)) by unfold wave; fun_prop).aestronglyMeasurable

end RootSieve.Amp
