import SqrtBound.InitialTail

/-! Insert the common Fourier integral, absorb the coefficient ratios, and
handle the negative frequencies by conjugation. -/

noncomputable section
open Filter MeasureTheory Finset
open scoped BigOperators Topology ContDiff ComplexConjugate
namespace RootSieve.Initial

def block (R : ℕ → ℂ) (M N : ℕ) (a b : ℕ → ℂ) : ℂ :=
  ∑ m ∈ box M, ∑ n ∈ box N, a m * b n * R (m*n)

def positive (W : ℝ → ℝ) (T : ℝ) (H d : ℕ) : ℂ :=
  ∑ h ∈ Icc 1 H, mode W T d h

def scale (M : ℕ) (a : ℕ → ℂ) (m : ℕ) : ℂ :=
  if m ∈ box M then a m * ((M / m : ℝ):ℂ) else 0

lemma scale_unit {M : ℕ} (hM : 1 ≤ M) {a : ℕ → ℂ} (ha : UnitCoeffs a) :
    UnitCoeffs (scale M a) := by
  intro m
  unfold scale
  split
  · rename_i hm
    have hle : M ≤ m := (mem_Ico.mp hm).1
    have hm0 : 0 < (m:ℝ) := by exact_mod_cast hM.trans hle
    rw [norm_mul, Complex.norm_of_nonneg (by positivity : 0 ≤ (M:ℝ)/m)]
    exact (mul_le_mul_of_nonneg_right (ha m) (by positivity : 0 ≤ (M:ℝ)/m)).trans
      (by rw [one_mul]; exact (div_le_one hm0).mpr (Nat.cast_le.mpr hle))
  · simp

private def lin (W : ℝ → ℝ) (f : ℝ → ℂ) : ℂ :=
  ∫ v : ℝ, (W v:ℂ) * f v

private lemma lin_sum {W : ℝ → ℝ} (hs : Continuous W) (hc : HasCompactSupport W)
    {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ) (hf : ∀ i, Continuous (f i)) :
    lin W (fun x ↦ ∑ i ∈ s, f i x) = ∑ i ∈ s, lin W (f i) := by
  have hc' : HasCompactSupport (fun x ↦ (W x : ℂ)) :=
    hc.comp_left (g := Complex.ofReal) Complex.ofReal_zero
  simp only [lin, Finset.mul_sum]
  apply integral_finsetSum
  intro i _
  exact ((Complex.continuous_ofReal.comp hs).mul (hf i)).integrable_of_hasCompactSupport
    hc'.mul_right

private lemma lin_mul (W : ℝ → ℝ) (a : ℂ) (f : ℝ → ℂ) :
    lin W (fun x ↦ a * f x) = a * lin W f := by
  unfold lin
  rw [← integral_const_mul]
  apply integral_congr_ae
  exact Eventually.of_forall fun x ↦ by dsimp only; ring

private lemma lin_S {W : ℝ → ℝ} (hs : Continuous W) (hc : HasCompactSupport W)
    (T : ℝ) (M N H : ℕ) (a b : ℕ → ℂ) :
    lin W (fun v ↦ S M N H (T^2+T*v) a b) =
      ∑ m ∈ box M, a m * ∑ n ∈ box N, b n *
        ∑ h ∈ Icc 1 H, lin W (fun v ↦ wave ((T^2+T*v)*h/((m:ℝ)*n))) := by
  unfold S
  rw [lin_sum hs hc]
  · apply sum_congr rfl
    intro m _
    rw [lin_mul, lin_sum hs hc]
    · congr 1
      apply sum_congr rfl
      intro n _
      rw [lin_mul, lin_sum hs hc]
      intro h
      unfold wave
      fun_prop
    · intro n
      unfold wave
      fun_prop
  · intro m
    unfold wave
    fun_prop

private lemma jacobian {T : ℝ} {M N m n : ℕ} (hM : 1 ≤ M) (hN : 1 ≤ N)
    (hm : m ∈ box M) (hn : n ∈ box N) :
    (T / ((m*n:ℕ):ℝ)) = T / ((M:ℝ)*N) * (M/m) * (N/n) := by
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hM.trans (mem_Ico.mp hm).1
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hN.trans (mem_Ico.mp hn).1
  have hm0 : 0 < (M:ℝ) := by exact_mod_cast hM
  have hn0 : 0 < (N:ℝ) := by exact_mod_cast hN
  rw [Nat.cast_mul]
  field_simp

theorem positive_integral {W : ℝ → ℝ} (hs : Continuous W) (hc : HasCompactSupport W)
    (T : ℝ) {M N : ℕ} (hM : 1 ≤ M) (hN : 1 ≤ N) (H : ℕ) (a b : ℕ → ℂ) :
    block (positive W T H) M N a b =
      ((T / ((M:ℝ)*N) : ℝ) : ℂ) *
        ∫ v : ℝ, (W v:ℂ) * S M N H (T^2+T*v) (scale M a) (scale N b) := by
  change _ = _ * lin W (fun v ↦ S M N H (T^2+T*v) (scale M a) (scale N b))
  rw [lin_S hs hc]
  simp only [block, positive, Finset.mul_sum]
  apply sum_congr rfl
  intro m hm
  apply sum_congr rfl
  intro n hn
  apply sum_congr rfl
  intro h _
  rw [mode, jacobian hM hN hm hn, Nat.cast_mul]
  simp only [lin, scale, hm, hn, ↓reduceIte, Complex.ofReal_mul]
  ring

private lemma block_pair (W : ℝ → ℝ) (T : ℝ) (M N H : ℕ) (a b : ℕ → ℂ) :
    block (fun d ↦ trunc W T d H) M N a b =
      block (positive W T H) M N a b +
        conj (block (positive W T H) M N (fun m ↦ conj (a m)) (fun n ↦ conj (b n))) := by
  simp only [block, trunc, paired, positive, map_sum, map_mul, starRingEnd_self_apply,
    Finset.sum_add_distrib, mul_add]

lemma eventual_phase {W : ℝ → ℝ} (hc : HasCompactSupport W) :
    ∀ᶠ T : ℝ in atTop, ∀ v, W v ≠ 0 → T^2/2 ≤ T^2+T*v ∧ T^2+T*v ≤ 2*T^2 := by
  obtain ⟨A, hA⟩ := hc.isCompact.isBounded.exists_norm_le
  filter_upwards [eventually_ge_atTop (2*A), eventually_ge_atTop (0:ℝ)] with T ht ht'
  intro v hv
  have hv' := hA v (subset_tsupport W hv)
  rw [Real.norm_eq_abs, abs_le] at hv'
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left hv'.1 ht',
    mul_le_mul_of_nonneg_left hv'.2 ht']

private lemma positive_bound {W : ℝ → ℝ} (hs : Continuous W) (hc : HasCompactSupport W)
    {T δ : ℝ} (ht : 0 < T) {M N : ℕ} (hM : 1 ≤ M) (hN : 1 ≤ N) (H : ℕ)
    (hS : ∀ v, W v ≠ 0 → ∀ a b, UnitCoeffs a → UnitCoeffs b →
      ‖S M N H (T^2+T*v) a b‖ ≤ (M:ℝ)*N*T^(-δ))
    {a b : ℕ → ℂ} (ha : UnitCoeffs a) (hb : UnitCoeffs b) :
    ‖block (positive W T H) M N a b‖ ≤ (∫ v : ℝ, |W v|) * T^(1-δ) := by
  have hm0 : 0 < (M:ℝ) := by exact_mod_cast hM
  have hn0 : 0 < (N:ℝ) := by exact_mod_cast hN
  rw [positive_integral hs hc T hM hN H a b, norm_mul, Complex.norm_of_nonneg (by positivity)]
  calc
    _ ≤ T / ((M:ℝ)*N) * ∫ v : ℝ, |W v| * ((M:ℝ)*N*T^(-δ)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply norm_integral_le_of_norm_le
        ((hs.integrable_of_hasCompactSupport hc).abs.mul_const _)
      refine Eventually.of_forall fun v ↦ ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      by_cases hv : W v = 0
      · simp [hv]
      exact mul_le_mul_of_nonneg_left (hS v hv _ _ (scale_unit hM ha) (scale_unit hN hb))
        (abs_nonneg _)
    _ = _ := by
      rw [integral_mul_const, sub_eq_add_neg, Real.rpow_add ht, Real.rpow_one]
      field_simp

theorem trunc_bound {W : ℝ → ℝ} (hs : Continuous W) (hc : HasCompactSupport W)
    {T δ : ℝ} (ht : 0 < T) {M N : ℕ} (hM : 1 ≤ M) (hN : 1 ≤ N) (H : ℕ)
    (hS : ∀ v, W v ≠ 0 → ∀ a b, UnitCoeffs a → UnitCoeffs b →
      ‖S M N H (T^2+T*v) a b‖ ≤ (M:ℝ)*N*T^(-δ))
    {a b : ℕ → ℂ} (ha : UnitCoeffs a) (hb : UnitCoeffs b) :
    ‖block (fun d ↦ trunc W T d H) M N a b‖ ≤
      (2 * ∫ v : ℝ, |W v|) * T^(1-δ) := by
  have ha' : UnitCoeffs (fun m ↦ conj (a m)) := fun m ↦ by simpa using ha m
  have hb' : UnitCoeffs (fun n ↦ conj (b n)) := fun n ↦ by simpa using hb n
  rw [block_pair, mul_assoc, two_mul]
  refine (norm_add_le _ _).trans (add_le_add (positive_bound hs hc ht hM hN H hS ha hb) ?_)
  rw [RCLike.norm_conj]
  exact positive_bound hs hc ht hM hN H hS ha' hb'

end RootSieve.Initial
