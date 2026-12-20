import SqrtBound.InitialPoisson

/-!
Apply Poisson summation to the multiples of a positive integer.  Pair each
positive frequency with its conjugate and cancel the zero term exactly.
-/
noncomputable section
open Filter MeasureTheory
open scoped BigOperators Topology ContDiff ComplexConjugate
namespace RootSieve.Initial

/-- Frequency h, including the Jacobian T/d. -/
def mode (W : ℝ → ℝ) (T : ℝ) (d : ℕ) (h : ℝ) : ℂ :=
  ((T / d : ℝ) : ℂ) *
    ∫ v : ℝ, (W v : ℂ) * wave ((T^2 + T*v)*h/d)

def paired (W : ℝ → ℝ) (T : ℝ) (d h : ℕ) : ℂ :=
  mode W T d h + conj (mode W T d h)

lemma mode_zero (W : ℝ → ℝ) (T : ℝ) (d : ℕ) :
    mode W T d 0 = ((T / d * ∫ v : ℝ, W v : ℝ) : ℂ) := by
  simp [mode, integral_complex_ofReal]

lemma mode_neg (W : ℝ → ℝ) (T : ℝ) (d : ℕ) (h : ℝ) :
    mode W T d (-h) = conj (mode W T d h) := by
  rw [mode, mode, map_mul, Complex.conj_ofReal, ← integral_conj]
  simp only [mul_neg, neg_div, wave_neg, map_mul, Complex.conj_ofReal]

private def progression (W : ℝ → ℝ) (T : ℝ) (d : ℕ) (x : ℝ) : ℂ :=
  W (((d:ℝ)*x - T^2)/T)

private lemma progression_smooth {W : ℝ → ℝ} (hW : ContDiff ℝ ∞ W) (T : ℝ) (d : ℕ) :
    ContDiff ℝ ∞ (progression W T d) :=
  Complex.ofRealCLM.contDiff.comp (hW.comp
    (show ContDiff ℝ ∞ (fun x : ℝ ↦ ((d:ℝ)*x-T^2)/T) by fun_prop))

private lemma progression_compact {W : ℝ → ℝ} (hW : HasCompactSupport W)
    {T : ℝ} (ht : 0 < T) {d : ℕ} (hd : 0 < d) :
    HasCompactSupport (progression W T d) := by
  let φ : ℝ → ℝ := fun v ↦ (T^2 + T*v)/d
  have hp : Continuous φ := by unfold φ; fun_prop
  apply HasCompactSupport.of_support_subset_isCompact (hW.isCompact.image hp)
  intro x hx
  refine ⟨((d:ℝ)*x-T^2)/T, subset_tsupport _ ?_, ?_⟩
  · intro hz
    exact hx (by simp [progression, hz])
  · unfold φ
    have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
    field_simp
    ring

/-- Change of variables x = (T²+Tv)/d. -/
private lemma progression_mode (W : ℝ → ℝ) {T : ℝ} (ht : 0 < T)
    {d : ℕ} (hd : 0 < d) (h : ℝ) :
    (∫ x : ℝ, progression W T d x * wave (x*h)) = mode W T d h := by
  let g : ℝ → ℂ := fun v ↦ (W v : ℂ) * wave ((T^2 + T*v)*h/d)
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  calc
    _ = ∫ x : ℝ, g ((d/T)*x + (-(T^2)/T)) := by
      apply integral_congr_ae
      refine Eventually.of_forall fun x ↦ ?_
      dsimp only [g, progression]
      rw [show ((d:ℝ) / T)*x + (-(T^2)/T) = ((d:ℝ)*x - T^2)/T by ring]
      rw [show (T^2 + T*(((d:ℝ)*x-T^2)/T))*h/d = x*h by field_simp; ring]
    _ = _ := by
      rw [Measure.integral_comp_mul_left (fun x ↦ g (x + (-(T^2)/T))) (d/T),
        integral_add_right_eq_self, inv_div, abs_of_pos (div_pos ht hd'), Complex.real_smul]
      rfl

theorem progression_poisson {W : ℝ → ℝ} (hs : ContDiff ℝ ∞ W) (hc : HasCompactSupport W)
    {T : ℝ} (ht : 0 < T) {d : ℕ} (hd : 0 < d) :
    Summable (fun n : ℤ ↦ mode W T d n) ∧
    ((∑' k : ℤ, W (((d:ℝ)*k - T^2)/T) : ℝ) : ℂ) = ∑' n : ℤ, mode W T d n := by
  have h := progression_smooth hs T d
  have h' := progression_compact hc ht hd
  have hm := fun n : ℤ ↦ progression_mode W ht hd n
  constructor
  · simp_rw [← hm]
    exact poisson_summable (progression W T d) h h'
  · rw [Complex.ofReal_tsum]
    simp_rw [← hm]
    exact poisson (progression W T d) h h'

private lemma symmetric_split (f : ℤ → ℂ) (h : Summable f) :
    Summable (fun n : ℕ ↦ f (n+1) + f (-(n+1))) ∧
    (∑' n : ℤ, f n) - f 0 = ∑' n : ℕ, (f (n+1) + f (-(n+1))) := by
  have h₁ := (summable_nat_add_iff 1).mpr h.nat_add_neg
  have h₂ := tsum_nat_add_neg h
  rw [h.nat_add_neg.tsum_eq_zero_add] at h₂
  simp only [Nat.cast_add_one, Nat.cast_zero, neg_zero] at h₁ h₂
  exact ⟨h₁, by rw [eq_sub_iff_add_eq.mpr h₂.symm]; ring⟩

theorem discrepancy_series {W : ℝ → ℝ} (hs : ContDiff ℝ ∞ W) (hc : HasCompactSupport W)
    {T : ℝ} (ht : 0 < T) {d : ℕ} (hd : 0 < d) :
    Summable (fun k : ℕ ↦ paired W T d (k+1)) ∧
    (discrepancy W T d : ℂ) = ∑' k : ℕ, paired W T d (k+1) := by
  obtain ⟨hsum, he⟩ := progression_poisson hs hc ht hd
  obtain ⟨hpair, hrest⟩ := symmetric_split (fun n : ℤ ↦ mode W T d n) hsum
  simp only [Int.cast_neg, Int.cast_add, Int.cast_one, Int.cast_natCast, mode_neg,
    Int.cast_zero, mode_zero] at hpair hrest
  rw [discrepancy, Complex.ofReal_sub, he]
  simpa only [paired, Nat.cast_add_one] using And.intro hpair hrest

/-- A uniform Fourier estimate. The bound is independent of T, d and h. -/
theorem mode_decay {W : ℝ → ℝ} (hs : ContDiff ℝ ∞ W) (hc : HasCompactSupport W) (J : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 0 < T → ∀ d h : ℕ, 0 < d →
      (T*h/d)^J * ‖paired W T d h‖ ≤ C * (T/d) := by
  have hc' : HasCompactSupport (fun x ↦ (W x : ℂ)) :=
    hc.comp_left (g := Complex.ofReal) Complex.ofReal_zero
  have hs' : ContDiff ℝ ∞ (fun x ↦ (W x : ℂ)) := Complex.ofRealCLM.contDiff.comp hs
  obtain ⟨C,hC,hbound⟩ := rapid_decay _ hs' hc' J
  refine ⟨2*C, by positivity, ?_⟩
  intro T ht d h hd
  let u : ℝ := T*h/d
  have hu : 0 ≤ u := by unfold u; positivity
  have hmode : mode W T d h = ((T / d : ℝ) : ℂ) * wave (T^2*h/d) *
      ∫ x : ℝ, (W x : ℂ) * wave (x*u) := by
    rw [mode, mul_assoc]
    congr 1
    rw [← integral_const_mul]
    apply integral_congr_ae
    refine Eventually.of_forall fun x ↦ ?_
    dsimp only
    rw [show (T^2 + T*x)*h/d = T^2*h/d + x*u by unfold u; ring, wave_add]
    ring
  have hb := hbound u
  rw [abs_of_nonneg hu] at hb
  calc
    _ ≤ u^J * (‖mode W T d h‖ + ‖conj (mode W T d h)‖) :=
      mul_le_mul_of_nonneg_left (norm_add_le _ _) (pow_nonneg hu _)
    _ = (u^J * ‖∫ x : ℝ, (W x : ℂ) * wave (x*u)‖) * (2*(T/d)) := by
      rw [RCLike.norm_conj, hmode, norm_mul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (by positivity : 0 ≤ T / d), norm_wave]
      ring
    _ ≤ C * (2*(T/d)) := mul_le_mul_of_nonneg_right hb (by positivity)
    _ = _ := by ring

end RootSieve.Initial
