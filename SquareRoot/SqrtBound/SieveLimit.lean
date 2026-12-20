import SqrtBound.SieveCover
import SqrtBound.SieveDensity
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The sieve parameters, normalized error and successive limits. -/

noncomputable section
open Filter MeasureTheory
open scoped BigOperators Topology ContDiff
namespace RootSieve.Sieve

def alpha (η : ℝ) := 2/3 - 4*η

def cutoff (T η : ℝ) := T ^ alpha η

lemma alpha_pos {η : ℝ} (hη : η < 1/100) : 0 < alpha η := by
  unfold alpha
  linarith

lemma level_eq_sq {T : ℝ} (ht : 0 < T) (η : ℝ) :
    limitM T η * limitN T η = (cutoff T η)^2 := by
  unfold limitM limitN cutoff alpha
  rw [sq, ← Real.rpow_add ht, ← Real.rpow_add ht]
  congr 1
  ring

lemma tendsto_cutoff {η : ℝ} (hη : η < 1/100) :
    Tendsto (fun T ↦ cutoff T η) atTop atTop := tendsto_rpow_atTop (alpha_pos hη)

lemma tendsto_level {η : ℝ} (hη : η < 1/100) :
    Tendsto (fun T ↦ limitM T η * limitN T η) atTop atTop := by
  apply (tendsto_rpow_atTop (show 0 < alpha η + alpha η from
    add_pos (alpha_pos hη) (alpha_pos hη))).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with T ht
  rw [level_eq_sq ht, Real.rpow_add ht, sq]
  rfl

/-- The main and bilinear terms after normalization by 2 log T / T.
The same fixed η is used for the sieve accuracy and the exponents. -/
def control (K C η δ μ B T : ℝ) : ℝ :=
  (2 / alpha η) * μ * (Real.log (cutoff T η) / Q (cutoff T η)) *
    (gammaExp + C * sieveError K 6 η (limitM T η * limitN T η))
  + (2 * (indices η).card * B) * (Real.log T / T ^ δ)

def leading (C η μ : ℝ) : ℝ :=
  (2 / alpha η) * μ * gammaExp⁻¹ * (gammaExp + C * η)

private lemma normalization {T η : ℝ} (ht : 1 < T) (hη : η < 1/100) (K C μ B δ : ℝ) :
    (T * μ * (Q (cutoff T η))⁻¹ *
        (gammaExp + C * sieveError K 6 η (limitM T η * limitN T η)) +
      (indices η).card * (B * T ^ (1-δ))) * Real.log (T^2) / T =
      control K C η δ μ B T := by
  have ht0 : 0 < T := by linarith
  have ha := alpha_pos hη
  have hq := Q_pos (cutoff T η)
  have hlog : Real.log (cutoff T η) = alpha η * Real.log T := Real.log_rpow ht0 _
  rw [control, hlog, Real.log_pow, Nat.cast_ofNat, Real.rpow_sub ht0, Real.rpow_one]
  field_simp

/-- All variables of the external theorems are instantiated here. -/
theorem pointwise_control (hI : IwaniecUpper) (hM : MertensProduct) :
    ∃ K C : ℝ, 0 < C ∧
      ∀ η : ℝ, 0 < η → η < 1/100 →
      ∀ W : ℝ → ℝ, Cover W →
      ∀ B δ T : ℝ, 1 < T → 2 ≤ cutoff T η →
        (∀ a b, UnitCoeffs a → UnitCoeffs b →
          ‖form (discrepancy W T) (limitM T η) (limitN T η) a b‖ ≤ B * T ^ (1-δ)) →
        primeRatio (T^2) ≤ control K C η δ (∫ x : ℝ, W x) B T := by
  obtain ⟨K, hK, hprod⟩ := productDensity hM
  obtain ⟨C, hC, hI⟩ := hI
  refine ⟨K, C, hC, ?_⟩
  intro η hη hη' W hW B δ T ht hy hb
  have ht0 : 0 < T := by linarith
  have hy0 : 0 < cutoff T η := by linarith
  have hy' : cutoff T η ≤ T^2 := by
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_le ht.le (by unfold alpha; linarith)
  have hM1 : 1 < limitM T η := Real.one_lt_rpow ht (by linarith)
  have hN1 : 1 < limitN T η := Real.one_lt_rpow ht (by linarith)
  have hlevel : cutoff T η ≤ Real.sqrt (limitM T η * limitN T η) := by
    rw [level_eq_sq ht0, Real.sqrt_sq hy0.le]
  have hs : Real.log (limitM T η * limitN T η) / Real.log (cutoff T η) = 2 := by
    rw [level_eq_sq ht0, Real.log_pow, Nat.cast_ofNat,
      mul_div_cancel_right₀ _ (Real.log_pos (show 1 < cutoff T η by linarith)).ne']
  obtain ⟨a,b,ha,hb',hu⟩ := hI K 6 hK (by norm_num) hprod powerDensity η hη (by linarith)
    (limitM T η) (limitN T η) (cutoff T η) hM1 hN1 hy hlevel (by rw [hs]; norm_num)
      (by rw [hs]; norm_num)
  have hX := mul_pos ht0 hW.mass_pos
  have hsieve := weighted_upper ha hb' hu window_pos (fun j _ ↦ hW.nonneg _)
    (weight_mass hW ht.le) hX (weightedRem_eq_discrepancy hW ht.le) hb
  rw [hs, show (2:ℝ) * gammaExp / 2 = gammaExp by ring] at hsieve
  have hc := (prime_count_le hW ht.le hy').trans hsieve
  rw [primeRatio, Real.sqrt_sq ht0.le, ← normalization ht hη']
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hc
    (Real.log_nonneg (by nlinarith : (1:ℝ) ≤ T^2))) ht0.le

private lemma tendsto_sieveError (K : ℝ) {η : ℝ} (hη : η < 1/100) :
    Tendsto (fun T ↦ sieveError K 6 η (limitM T η * limitN T η)) atTop (𝓝 η) := by
  have hlog := Real.tendsto_log_atTop.comp (tendsto_level hη)
  have hzero := (tendsto_rpow_neg_atTop (show 0 < (1:ℝ)/3 by norm_num)).comp hlog
  have h := (tendsto_const_nhds (x := η)).add
    ((tendsto_const_nhds (x := 1 / η^8 * Real.exp (K+6))).mul hzero)
  simpa only [sieveError, Function.comp_def, neg_div, mul_zero, add_zero] using h

theorem tendsto_control (hM : MertensProduct) (K C μ B : ℝ)
    {η δ : ℝ} (hη : η < 1/100) (hδ : 0 < δ) :
    Tendsto (control K C η δ μ B) atTop (𝓝 (leading C η μ)) := by
  have h1 := (tendsto_const_nhds (x := (2 / alpha η) * μ)).mul
    ((tendsto_mertens hM).comp (tendsto_cutoff hη))
  have h2 := (tendsto_const_nhds (x := gammaExp)).add
    ((tendsto_const_nhds (x := C)).mul (tendsto_sieveError K hη))
  have h3 := (tendsto_const_nhds (x := 2 * ((indices η).card:ℝ) * B)).mul
    (isLittleO_log_rpow_atTop hδ).tendsto_div_nhds_zero
  unfold control leading
  simpa only [mul_zero, add_zero, Function.comp_def] using (h1.mul h2).add h3

private lemma leading_small (C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ η < 1/100 ∧ leading C η (1+η) < 3+ε := by
  have hc : ContinuousAt (fun η ↦ leading C η (1+η)) 0 := by
    unfold leading alpha
    fun_prop (disch := norm_num)
  have he : leading C 0 (1+0) = 3 := by
    have he' := gammaExp_pos
    unfold leading alpha
    field_simp
    ring
  have hlim : Tendsto (fun η ↦ leading C η (1+η)) (𝓝[>] (0:ℝ)) (𝓝 3) := by
    rw [← he]
    exact hc.tendsto.mono_left nhdsWithin_le_nhds
  have h0 : ∀ᶠ η in 𝓝[>] (0:ℝ), 0 < η := self_mem_nhdsWithin
  have h1 : ∀ᶠ η in 𝓝[>] (0:ℝ), η < 1/100 :=
    (gt_mem_nhds (by norm_num : (0:ℝ) < 1/100) : ∀ᶠ η in 𝓝 (0:ℝ), η < 1/100).filter_mono
      nhdsWithin_le_nhds
  exact (h0.and (h1.and (hlim.eventually_lt_const (by linarith : (3:ℝ) < 3+ε)))).exists

theorem eventual_at_squares (hI : IwaniecUpper) (hM : MertensProduct) (hB : BilinearBound)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ T : ℝ in atTop, primeRatio (T^2) ≤ 3+ε := by
  obtain ⟨K, C, hC, hpoint⟩ := pointwise_control hI hM
  obtain ⟨η, hη, hη', hlead⟩ := leading_small C hε
  obtain ⟨W, hW, hm⟩ := exists_cover hη (by linarith)
  have hδ : 0 < η/16 := by linarith
  obtain ⟨B, _, hform⟩ := hB W hW.smooth hW.compact η hη hη' (η/16) hδ (by linarith)
  have hlead' : leading C η (∫ x : ℝ, W x) < 3+ε := by
    apply lt_of_le_of_lt _ hlead
    unfold leading
    have ha := alpha_pos hη'
    have he := gammaExp_pos
    gcongr
  have hc := tendsto_control hM K C (∫ x : ℝ, W x) B hη' hδ
  filter_upwards [eventually_gt_atTop (1:ℝ),
    (tendsto_cutoff hη').eventually (eventually_ge_atTop 2), hform,
    hc.eventually_lt_const hlead'] with T ht hy hf hlt
  exact (hpoint η hη hη' W hW B (η/16) T ht hy hf).trans hlt.le

end RootSieve.Sieve
