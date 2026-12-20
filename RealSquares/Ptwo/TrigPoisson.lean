import Ptwo.TrigDecay
import Mathlib.Analysis.Fourier.PoissonSummation

/-! Poisson summation with arbitrary real translation, dilation, and twist.
The conditional summability premise of the Mathlib theorem is discharged
by the cubic Fourier envelope proved for the window. -/
noncomputable section
open Filter MeasureTheory Real Asymptotics
open scoped BigOperators Topology ComplexConjugate FourierTransform
namespace Ptwo.Trig

def mode (X H r : ℝ) : ℂ := (hat (H*r):ℂ) * wave (X*r)

@[simp] lemma mode_zero (X H : ℝ) : mode X H 0 = 1 := by simp [mode]

lemma mode_neg (X H r : ℝ) : mode X H (-r) = conj (mode X H r) := by
  simp only [mode,mul_neg,hat_neg,wave_neg,map_mul,Complex.conj_ofReal]

lemma norm_mode (X H r : ℝ) : ‖mode X H r‖ = |hat (H*r)| := by
  rw [mode,norm_mul,Complex.norm_real,Real.norm_eq_abs,norm_wave,mul_one]

lemma summable_mode (X H a θ : ℝ) (hh : 0 < H) (ha : 0 < a) :
    Summable fun n : ℤ ↦ mode X H ((θ+n)/a) := by
  apply summable_of_isBigO (Real.summable_abs_int_rpow (by norm_num : (1:ℝ) < 3))
  apply IsBigO.of_bound (0.08 * (2*a/H)^3)
  have hlarge : ∀ᶠ n : ℤ in cofinite, 2*|θ| < |(n:ℝ)| := by
    simpa only [Function.comp_apply,Real.norm_eq_abs] using
      (tendsto_norm_cocompact_atTop.comp Int.tendsto_coe_cofinite).eventually
        (eventually_gt_atTop (2*|θ|))
  filter_upwards [hlarge] with n hn
  have hN : 0 < |(n:ℝ)| := lt_of_le_of_lt (by positivity) hn
  have hlow : |(n:ℝ)|/2 ≤ |θ + (n:ℝ)| := by
    have h := abs_add_le (θ+(n:ℝ)) (-θ)
    rw [add_right_comm, add_neg_cancel, zero_add, abs_neg] at h
    linarith
  have hscale : H * |(n:ℝ)| / (2*a) ≤ |H*((θ+n)/a)| := by
    rw [abs_mul,abs_div,abs_of_pos hh,abs_of_pos ha]
    calc
      _ = H * (|(n:ℝ)| / 2 / a) := by ring
      _ ≤ _ := by gcongr
  have hbd := (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) hscale 3)
    (abs_nonneg (hat (H*((θ+n)/a))))).trans (hat_cubic _)
  rw [norm_mode, Real.rpow_neg (abs_nonneg _), show |(n:ℝ)|^(3:ℝ) = |(n:ℝ)|^3 by
    norm_cast, Real.norm_of_nonneg (by positivity : 0 ≤ (|(n:ℝ)|^3)⁻¹)]
  apply (mul_le_mul_iff_right₀ (show 0 < (H * |(n:ℝ)| / (2*a))^3 by positivity)).mp
  exact hbd.trans_eq (by field_simp)

def twist (X H a θ x : ℝ) : ℂ := (W ((a*x-X)/H):ℂ) * wave (x*θ)

private lemma twist_compact (X H a θ : ℝ) (hh : 0 < H) (ha : 0 < a) :
    HasCompactSupport (twist X H a θ) := by
  let φ : ℝ → ℝ := fun v ↦ (X+H*v)/a
  have hp : Continuous φ := by unfold φ; fun_prop
  apply HasCompactSupport.of_support_subset_isCompact (compact_W.isCompact.image hp)
  intro x hx
  refine ⟨(a*x-X)/H, subset_tsupport _ ?_, ?_⟩
  · intro hz
    exact hx (by simp [twist,hz])
  · unfold φ
    field_simp
    ring

lemma fourier_twist (X H a θ n : ℝ) (hh : 0 < H) (ha : 0 < a) :
    𝓕 (twist X H a θ) (-n) = ((H/a:ℝ):ℂ) * mode X H ((θ+n)/a) := by
  let u := (θ+n)/a
  let g (v : ℝ) := (W v:ℂ) * wave (v*(H*u)) * wave (X*u)
  rw [Real.fourier_real_eq_integral_exp_smul]
  calc
    _ = ∫ x : ℝ, g ((a/H)*x + (-X/H)) := by
      apply integral_congr_ae
      refine Eventually.of_forall fun x ↦ ?_
      dsimp only [g,twist]
      rw [smul_eq_mul, show -2*π*x*(-n) = 2*π*(x*n) by ring]
      change wave (x*n) * ((W ((a*x-X)/H) : ℂ) * wave (x*θ)) = _
      rw [show a/H*x + (-X/H) = (a*x-X)/H by ring, mul_assoc (W _ : ℂ),
        ← wave_add, show (a*x-X)/H * (H*u) + X*u = x*θ+x*n by
          unfold u; field_simp; ring, wave_add]
      ring
    _ = _ := by
      rw [Measure.integral_comp_mul_left (fun x ↦ g (x + (-X/H))) (a/H),
        integral_add_right_eq_self, inv_div, abs_of_pos (div_pos hh ha), Complex.real_smul]
      unfold g
      rw [integral_mul_const, integral_window]
      rfl

theorem poisson (X H a θ : ℝ) (hh : 0 < H) (ha : 0 < a) :
    (∑' n : ℤ, twist X H a θ n) =
      ((H/a:ℝ):ℂ) * ∑' n : ℤ, mode X H ((θ+n)/a) := by
  have hc : Continuous (twist X H a θ) := by
    unfold twist
    exact (Complex.continuous_ofReal.comp (continuous_W.comp (by fun_prop))).mul
      (continuous_wave.comp (by fun_prop))
  have hO : (twist X H a θ) =O[cocompact ℝ] (fun x : ℝ ↦ |x|^(-(2:ℝ))) := by
    apply IsBigO.of_bound 0
    filter_upwards [(twist_compact X H a θ hh ha).isCompact.compl_mem_cocompact] with x hx
    have hx' : twist X H a θ x = 0 := by
      by_contra hne
      exact hx (subset_tsupport _ hne)
    simp [hx']
  have hneg : ∀ n : ℤ, 𝓕 (twist X H a θ) ((Equiv.neg ℤ n : ℤ):ℝ) =
      ((H/a:ℝ):ℂ) * mode X H ((θ+n)/a) := by
    intro n
    simpa using fourier_twist X H a θ n hh ha
  have hs : Summable (fun n : ℤ ↦ 𝓕 (twist X H a θ) (n:ℝ)) := by
    rw [← (Equiv.neg ℤ).summable_iff]
    simpa only [Function.comp_def,hneg] using
      ((summable_mode X H a θ hh ha).mul_left ((H/a:ℝ):ℂ))
  have hp := Real.tsum_eq_tsum_fourier_of_rpow_decay_of_summable hc one_lt_two hO hs 0
  calc
    _ = ∑' n : ℤ, 𝓕 (twist X H a θ) (n:ℝ) := by simpa using hp
    _ = ∑' n : ℤ, 𝓕 (twist X H a θ) ((Equiv.neg ℤ n : ℤ):ℝ) :=
      ((Equiv.neg ℤ).tsum_eq fun n : ℤ ↦ 𝓕 (twist X H a θ) (n:ℝ)).symm
    _ = _ := by simp only [hneg,tsum_mul_left]

end Ptwo.Trig
