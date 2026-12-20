import SqrtBound.AmpWave

/-!
# Section 4: removing the stationary-phase amplitude

The integral of the absolute value of the Fourier weight depends only
on the original window. The mean over the outer indices is taken inside
this integral, preserving one common twist of the k sequence.
-/

noncomputable section
open Finset MeasureTheory
namespace RootSieve
namespace Amp

variable {M H : ℕ} {ψ : ℝ → ℝ} {A : Finset Triple} {I : Finset ℕ} {x F L V : ℝ}

def line (S : Spectrum ψ) (M H : ℕ) (x : ℝ) (I : Finset ℕ) (j : DualIndex) (t : ℝ) :=
  ∑ k ∈ I, atom S M H x j k t

theorem line_integrable (S : Spectrum ψ) (M H : ℕ) (x : ℝ) (I : Finset ℕ) (j : DualIndex) :
    Integrable (line S M H x I j) :=
  integrable_finsetSum I (fun k _ => atom_integrable S M H x j k)

theorem line_integral (S : Spectrum ψ) (H : ℕ) {j : DualIndex}
    (hM : 1 ≤ M) (hx : 0 < x) (hc : 1 ≤ den j.1) (hi : ∀ k ∈ I, 1 ≤ k) (hl : 1 ≤ j.2) :
    (∫ t, line S M H x I j t) =
      ∑ k ∈ I, (mult H j.1.2.1 j.1.2.2 k : ℂ) * leading ψ M x (den j.1) k j.2 := by
  unfold line
  rw [integral_finsetSum I (fun k _ => atom_integrable S M H x j k)]
  exact sum_congr rfl fun k hk => atom_integral S H hM hx hc (hi k hk) hl

def total (S : Spectrum ψ) (M H : ℕ) (x L : ℝ) (A : Finset Triple) (I : Finset ℕ) (t : ℝ) :=
  ∑ j ∈ A ×ˢ dual L, ‖line S M H x I j t‖

theorem total_integrable (S : Spectrum ψ) (M H : ℕ) (x L : ℝ) (A : Finset Triple) (I : Finset ℕ) :
    Integrable (total S M H x L A I) :=
  integrable_finsetSum _ (fun j _ => (line_integrable S M H x I j).norm)

theorem lead_integral_le (S : Spectrum ψ) (H : ℕ) (L : ℝ) (hM : 1 ≤ M) (hx : 0 < x)
    (hc : ∀ u ∈ A, 1 ≤ den u) (hi : ∀ k ∈ I, 1 ≤ k) :
    leadMean ψ M H x L A I ≤ ∫ t, total S M H x L A I t := by
  unfold total leadMean
  rw [integral_finsetSum _ (fun j _ => (line_integrable S M H x I j).norm), sum_product]
  refine sum_le_sum fun u hu => ?_
  simp only [mul_sum]
  rw [sum_comm]
  refine norm_sum_le_of_le _ fun l hl => ?_
  rw [← line_integral S H (j:=(u,l)) hM hx (hc u hu) hi (dual_pos hl)]
  exact norm_integral_le_integral_norm _

theorem total_le (S : Spectrum ψ) (t : ℝ) (hM : 1 ≤ M) (hx : 0 < x) (hF : 0 < F)
    (hc : ∀ u ∈ A, 1 ≤ den u) (hi : ∀ k ∈ I, 1 ≤ k)
    (hv : ∀ a : ℕ → ℂ, UnitCoeffs a → rootMean H x (F/M) A I a ≤ V) :
    total S M H x (F/M) A I t ≤ ‖S.g t‖ * (8 * ((M:ℝ)/Real.sqrt F) * V) := by
  rw [← mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hv (coeff t) (coeff_unit t)) (by positivity))
  unfold total rootMean
  rw [mul_sum]
  refine sum_le_sum fun j hj => ?_
  obtain ⟨hu, hl⟩ := mem_product.mp hj
  have he : line S M H x I j t =
      factor S M x j t * ∑ k ∈ I, (mult H j.1.2.1 j.1.2.2 k : ℂ) *
        twistRoot x (den j.1) j.2 (coeff t) k := by
    rw [mul_sum]
    exact sum_congr rfl fun k hk => atom_split S H t hM hx (hc _ hu) (hi k hk) (dual_pos hl)
  rw [he, norm_mul, factor_norm, mul_comm (amplitude _ _)]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (amplitude_le hM hF hl) (norm_nonneg _)) (norm_nonneg _)

theorem remove_amplitude (S : Spectrum ψ) (hM : 1 ≤ M) (hx : 0 < x) (hF : 0 < F)
    (hc : ∀ u ∈ A, 1 ≤ den u) (hi : ∀ k ∈ I, 1 ≤ k)
    (hv : ∀ a : ℕ → ℂ, UnitCoeffs a → rootMean H x (F/M) A I a ≤ V) :
    leadMean ψ M H x (F/M) A I ≤
      (8 * ∫ t, ‖S.g t‖) * ((M:ℝ) / Real.sqrt F) * V := by
  refine (lead_integral_le S H (F/M) hM hx hc hi).trans ?_
  calc
    _ ≤ ∫ t, ‖S.g t‖ * (8 * ((M:ℝ)/Real.sqrt F) * V) :=
      integral_mono (total_integrable S _ _ _ _ _ _) (S.integrable.norm.mul_const _)
        (fun t => total_le S t hM hx hF hc hi hv)
    _ = _ := by rw [integral_mul_const]; ring

end Amp

theorem amplitudeBound : AmplitudeBound := by
  intro ψ hψ
  obtain ⟨S⟩ := Amp.spectrum_exists hψ
  refine ⟨max 1 (8 * ∫ t, ‖S.g t‖), le_max_left _ _, ?_⟩
  intro M H x F A I V hM hx hF hc hi hv hmean
  refine (Amp.remove_amplitude S hM hx hF hc hi hmean).trans ?_
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) hv

end RootSieve
