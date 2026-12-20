import SqrtBound.Wave
import Mathlib.Analysis.Fourier.PoissonSummation

/-!
Poisson summation in the paper's positive-frequency convention.  The
normalization and all decay and summability inputs are proved via Mathlib's
Schwartz-space Fourier transform.
-/

noncomputable section
open Filter MeasureTheory
open scoped BigOperators Topology ContDiff ComplexConjugate SchwartzMap FourierTransform

namespace RootSieve.Initial

lemma integral_wave_eq_fourier (f : ℝ → ℂ) (u : ℝ) :
    (∫ x : ℝ, f x * wave (x*u)) = 𝓕 f (-u) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  apply integral_congr_ae
  exact Eventually.of_forall fun x ↦ by
    dsimp only
    rw [smul_eq_mul, mul_comm, wave, show -2 * Real.pi * x * -u =
      2 * Real.pi * (x * u) by ring]

theorem poisson_summable (f : ℝ → ℂ) (hs : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    Summable (fun n : ℤ ↦ ∫ x : ℝ, f x * wave (x*n)) := by
  let g := hc.toSchwartzMap hs
  have h : Summable (fun n : ℤ ↦ 𝓕 g (n:ℝ)) := by
    apply summable_of_isBigO (Real.summable_abs_int_rpow one_lt_two)
    exact ((𝓕 g).isBigO_cocompact_rpow (-2)).comp_tendsto Int.tendsto_coe_cofinite
  have hn := (Equiv.neg ℤ).summable_iff.mpr h
  simp only [integral_wave_eq_fourier]
  convert hn using 1
  ext n
  simp [g, SchwartzMap.fourier_coe]
  rfl

/-- Poisson summation with reversed frequency. -/
theorem poisson (f : ℝ → ℂ) (hs : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    (∑' n : ℤ, f n) = ∑' n : ℤ, ∫ x : ℝ, f x * wave (x*n) := by
  let g := hc.toSchwartzMap hs
  calc
    _ = ∑' n : ℤ, 𝓕 g (n:ℝ) := by
      simpa [g] using g.tsum_eq_tsum_fourier 0
    _ = ∑' n : ℤ, 𝓕 g ((Equiv.neg ℤ n : ℤ) : ℝ) :=
      ((Equiv.neg ℤ).tsum_eq fun n : ℤ ↦ 𝓕 g (n:ℝ)).symm
    _ = _ := by
      apply tsum_congr
      intro n
      simp [integral_wave_eq_fourier, g, SchwartzMap.fourier_coe]
      rfl

theorem rapid_decay (f : ℝ → ℂ) (hs : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (J : ℕ) : ∃ C : ℝ, 0 < C ∧
      ∀ u : ℝ, |u|^J * ‖∫ x : ℝ, f x * wave (x*u)‖ ≤ C := by
  let g := hc.toSchwartzMap hs
  let C := (SchwartzMap.seminorm ℝ J 0) (𝓕 g)
  have hn : 0 ≤ C := apply_nonneg _ _
  refine ⟨C+1, by linarith, ?_⟩
  intro u
  have h : ‖-u‖^J * ‖𝓕 g (-u)‖ ≤ C :=
    SchwartzMap.norm_pow_mul_le_seminorm ℝ (𝓕 g) J (-u)
  rw [integral_wave_eq_fourier]
  apply le_trans _ (show C ≤ C+1 by linarith)
  simpa [g, SchwartzMap.fourier_coe] using! h

end RootSieve.Initial
