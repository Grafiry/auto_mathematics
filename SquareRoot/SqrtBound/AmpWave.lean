import SqrtBound.AmpFourier

/-!
# Factoring each Fourier mode

The logarithm of the saddle is a term independent of k plus (log k)/2.
Its second part induces a single coefficient sequence for the whole
outer sum. The remaining phase and the eighth-turn factor have norm one.
-/

noncomputable section
open Finset MeasureTheory
namespace RootSieve.Amp

variable {M c k l : ℕ} {x F L : ℝ} {ψ : ℝ → ℝ}

def amplitude (M l : ℕ) := Real.sqrt ((M:ℝ)/(2*l))

def coeff (t : ℝ) (k : ℕ) := wave (t * (Real.log k/2))

def outerLog (M : ℕ) (x : ℝ) (c l : ℕ) := Real.log (x / ((M:ℝ)^2 * c * l)) / 2

theorem coeff_unit (t : ℝ) : UnitCoeffs (coeff t) := fun _ => (norm_wave _).le

theorem dual_pos (hl : l ∈ dual L) : 1 ≤ l :=
  (mem_Icc.mp (mem_filter.mp hl).1).1

theorem amplitude_le (hM : 1 ≤ M) (hF : 0 < F) (hl : l ∈ dual (F/M)) :
    amplitude M l ≤ 8 * ((M:ℝ) / Real.sqrt F) := by
  have hm : 0 < (M:ℝ) := by exact_mod_cast hM
  have hl' : 0 < (l:ℝ) := by exact_mod_cast dual_pos hl
  have h := (mem_filter.mp hl).2
  rw [div_le_iff₀ (by norm_num : (0:ℝ) < 128), div_le_iff₀ hm] at h
  unfold amplitude
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  rw [mul_pow, div_pow, Real.sq_sqrt hF.le, ← mul_div_assoc,
    div_le_div_iff₀ (by positivity) hF]
  nlinarith only [mul_le_mul_of_nonneg_left h hm.le]

theorem saddle_pos (hM : 1 ≤ M) (hx : 0 < x) (hc : 1 ≤ c) (hk : 1 ≤ k) (hl : 1 ≤ l) :
    0 < saddle M x c k l := by
  unfold saddle
  positivity

theorem saddle_log (hM : 1 ≤ M) (hx : 0 < x) (hc : 1 ≤ c) (hk : 1 ≤ k) (hl : 1 ≤ l) :
    Real.log (saddle M x c k l) = outerLog M x c l + Real.log k / 2 := by
  unfold saddle outerLog
  rw [Real.log_sqrt (by positivity), mul_div_right_comm, Real.log_mul (by positivity)
    (by positivity), add_div]

abbrev DualIndex := Triple × ℕ

def atom (S : Spectrum ψ) (M H : ℕ) (x : ℝ) (j : DualIndex) (k : ℕ) (t : ℝ) : ℂ :=
  (mult H j.1.2.1 j.1.2.2 k : ℂ) *
    ((amplitude M j.2 : ℂ) *
      (S.g t * wave (t * Real.log (saddle M x (den j.1) k j.2))) *
      wave (radPhase x (den j.1) k j.2 + 1/8))

theorem atom_integrable (S : Spectrum ψ) (M H : ℕ) (x : ℝ) (j : DualIndex) (k : ℕ) :
    Integrable (atom S M H x j k) :=
  (((integrable_mode S _).const_mul _).mul_const _).const_mul _

theorem atom_integral (S : Spectrum ψ) (H : ℕ) {j : DualIndex}
    (hM : 1 ≤ M) (hx : 0 < x) (hc : 1 ≤ den j.1) (hk : 1 ≤ k) (hl : 1 ≤ j.2) :
    (∫ t, atom S M H x j k t) =
      (mult H j.1.2.1 j.1.2.2 k : ℂ) * leading ψ M x (den j.1) k j.2 := by
  unfold atom
  rw [integral_const_mul, integral_mul_const, integral_const_mul, ← S.repr _
    (saddle_pos hM hx hc hk hl)]
  rfl

def factor (S : Spectrum ψ) (M : ℕ) (x : ℝ) (j : DualIndex) (t : ℝ) :=
  (amplitude M j.2 : ℂ) * S.g t * wave (t * outerLog M x (den j.1) j.2) * wave (1/8)

theorem atom_split (S : Spectrum ψ) (H : ℕ) {j : DualIndex} (t : ℝ)
    (hM : 1 ≤ M) (hx : 0 < x) (hc : 1 ≤ den j.1) (hk : 1 ≤ k) (hl : 1 ≤ j.2) :
    atom S M H x j k t =
      factor S M x j t * ((mult H j.1.2.1 j.1.2.2 k : ℂ) *
        twistRoot x (den j.1) j.2 (coeff t) k) := by
  unfold atom factor twistRoot coeff
  rw [saddle_log hM hx hc hk hl, mul_add, wave_add, wave_add]
  ring

theorem factor_norm (S : Spectrum ψ) (M : ℕ) (x : ℝ) (j : DualIndex) (t : ℝ) :
    ‖factor S M x j t‖ = amplitude M j.2 * ‖S.g t‖ := by
  have hp : 0 ≤ amplitude M j.2 := Real.sqrt_nonneg _
  simp [factor, hp]

end RootSieve.Amp
