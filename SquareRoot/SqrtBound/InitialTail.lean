import SqrtBound.InitialProgression

/-!
Uniform truncation before estimating a block.  Two powers of decay give a
summable h⁻² and the other powers absorb the loss from d ≤ 4T².  This same
bound handles heights less than one, where the finite sum is empty.
-/

noncomputable section
open Filter MeasureTheory Finset
open scoped BigOperators Topology ContDiff ComplexConjugate
namespace RootSieve.Initial

def trunc (W : ℝ → ℝ) (T : ℝ) (d H : ℕ) : ℂ :=
  ∑ h ∈ Icc 1 H, paired W T d h

private lemma decay_scale {T η d h : ℝ} {J : ℕ} (ht : 1 ≤ T) (hd : 0 < d)
    (hd' : d ≤ 4*T^2) (hh : 0 < h) (hs : d ≤ 4 * h * T^(1-η))
    (hJ : 3 ≤ η*J) :
    T * h^2 / (4^J*16) ≤ (T*h/d)^(J+2) := by
  have ht0 : 0 < T := zero_lt_one.trans_le ht
  have hu : T^η / 4 ≤ T*h/d := by
    rw [div_le_div_iff₀ (by norm_num) hd]
    calc
      _ ≤ T^η * (4*h*T^(1-η)) := mul_le_mul_of_nonneg_left hs (by positivity)
      _ = T*h*4 := by
        rw [Real.rpow_sub ht0, Real.rpow_one]
        field_simp
  have hv : h/(4*T) ≤ T*h/d := by
    rw [div_le_div_iff₀ (by positivity) hd]
    calc
      _ ≤ h*(4*T^2) := mul_le_mul_of_nonneg_left hd' hh.le
      _ = _ := by ring
  have hj : T^3 ≤ (T^η)^J := by
    rw [← Real.rpow_mul_natCast ht0.le]
    have h := Real.rpow_le_rpow_of_exponent_le ht hJ
    simpa using h
  calc
    _ = T^3 / 4^J * (h/(4*T))^2 := by field_simp; norm_num
    _ ≤ (T^η)^J / 4^J * (h/(4*T))^2 := by gcongr
    _ ≤ _ := by
      rw [← div_pow, pow_add]
      gcongr

/-- A bound for every individual discarded frequency. -/
theorem individual_tail {W : ℝ → ℝ} (hs : ContDiff ℝ ∞ W) (hc : HasCompactSupport W)
    {η : ℝ} (hη : 0 < η) :
    ∃ A : ℝ, 0 < A ∧ ∀ T : ℝ, 1 ≤ T → ∀ d h : ℕ, 0 < d → 0 < h →
      (d:ℝ) ≤ 4*T^2 → (d:ℝ) ≤ 4*h*T^(1-η) →
      ‖paired W T d h‖ ≤ A / d * (1 / (h:ℝ)^2) := by
  obtain ⟨J, hJ⟩ := exists_nat_gt (3 / η)
  have hJ' : (3:ℝ) ≤ η*J := by rw [mul_comm]; exact ((div_lt_iff₀ hη).mp hJ).le
  obtain ⟨C,hC,hc'⟩ := mode_decay hs hc (J+2)
  refine ⟨C * (4^J*16), by positivity, ?_⟩
  intro T ht d h hd hh hd' hh'
  have ht0 := zero_lt_one.trans_le ht
  have hd0 : 0 < (d:ℝ) := by exact_mod_cast hd
  have hh0 : 0 < (h:ℝ) := by exact_mod_cast hh
  have hb := (mul_le_mul_of_nonneg_right (decay_scale ht hd0 hd' hh0 hh' hJ')
    (norm_nonneg (paired W T d h))).trans (hc' T ht0 d h hd)
  apply (mul_le_mul_iff_right₀ (show 0 < T * (h:ℝ)^2 / (4^J*16) by positivity)).mp
  exact hb.trans_eq (by field_simp)

private lemma split_series (f : ℕ → ℂ) (h : Summable fun k ↦ f (k+1)) (H : ℕ) :
    (∑' k : ℕ, f (k+1)) - (∑ i ∈ Icc 1 H, f i) = ∑' k : ℕ, f (k+H+1) := by
  have hi : ∑ k ∈ range H, f (k+1) = ∑ i ∈ Icc 1 H, f i := by
    apply sum_bij (fun k _ ↦ k+1)
    · intro k hk
      simp only [mem_range] at hk
      exact mem_Icc.mpr (by omega)
    · intro i _ j _ hij
      omega
    · intro i hi
      simp only [mem_Icc] at hi
      exact ⟨i-1, mem_range.mpr (by omega), by omega⟩
    · intro k _
      rfl
  rw [← h.sum_add_tsum_nat_add H, hi, add_sub_cancel_left]

private def zeta2 : ℝ := ∑' k : ℕ, 1 / ((k:ℝ)+1)^2
private lemma summable_zeta2 : Summable (fun k : ℕ ↦ 1 / ((k:ℝ)+1)^2) := by
  have h : Summable (fun k : ℕ ↦ 1 / (k:ℝ)^2) :=
    Real.summable_one_div_nat_pow.mpr (by norm_num)
  simpa only [Nat.cast_add_one] using (summable_nat_add_iff 1).mpr h

/-- Truncating at the same height throughout the block costs O(1/d). -/
theorem truncated_error {W : ℝ → ℝ} (hs : ContDiff ℝ ∞ W) (hc : HasCompactSupport W)
    {η : ℝ} (hη : 0 < η) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ T : ℝ, 1 ≤ T → ∀ d : ℕ, 0 < d → ∀ H : ℝ, 0 ≤ H →
      (d:ℝ) ≤ 4*T^2 → (d:ℝ) ≤ 4*H*T^(1-η) →
      ‖(discrepancy W T d : ℂ) - trunc W T d ⌊H⌋₊‖ ≤ A / d := by
  obtain ⟨A,hA,htail⟩ := individual_tail hs hc hη
  have hz : 0 ≤ zeta2 := tsum_nonneg fun _ ↦ by positivity
  refine ⟨A * zeta2, mul_nonneg hA.le hz, ?_⟩
  intro T ht d hd H hH hd' hdH
  obtain ⟨hsum, he⟩ := discrepancy_series hs hc (zero_lt_one.trans_le ht) hd
  have hs' := ((summable_nat_add_iff ⌊H⌋₊).mpr hsum).norm
  rw [he, trunc, split_series _ hsum]
  refine (norm_tsum_le_tsum_norm hs').trans ?_
  calc
    _ ≤ ∑' k : ℕ, A / d * (1 / ((k:ℝ)+1)^2) := by
      apply Summable.tsum_le_tsum _ hs' (summable_zeta2.mul_left _)
      intro k
      have hh : H ≤ ((k+⌊H⌋₊+1:ℕ):ℝ) := by
        push_cast
        linarith [Nat.lt_floor_add_one H, Nat.cast_nonneg (α := ℝ) k]
      have hdH' : (d:ℝ) ≤ 4*((k+⌊H⌋₊+1:ℕ):ℝ)*T^(1-η) := by
        refine hdH.trans ?_
        have ht0 := zero_lt_one.trans_le ht
        gcongr
      refine (htail T ht d (k+⌊H⌋₊+1) hd (by omega) hd' hdH').trans ?_
      push_cast
      gcongr
      exact le_add_of_nonneg_right (by positivity)
    _ = _ := by rw [tsum_mul_left, zeta2]; ring

end RootSieve.Initial
