import SqrtBound.InitialIntegral
import SqrtBound.ReduceDyadic

/-! Dyadic partition and recombination. The same power-of-two bases are
used as in the reduction from the S sum to rational differences. -/

noncomputable section
open Filter MeasureTheory Finset
open scoped BigOperators Topology ContDiff ComplexConjugate
namespace RootSieve.Initial
open Reduce

def restrict (R : ℝ) (a : ℕ → ℂ) (j : ℕ) : ℂ := if j ∈ upto R then a j else 0

lemma restrict_unit (R : ℝ) {a : ℕ → ℂ} (ha : UnitCoeffs a) :
    UnitCoeffs (restrict R a) := by
  intro j
  unfold restrict
  split
  · exact ha j
  · simp

private lemma sum_upto (R : ℝ) (f : ℕ → ℂ) :
    (∑ j ∈ upto R, f j) =
      ∑ D ∈ bands ⌊R⌋₊, ∑ j ∈ box D, if j ∈ upto R then f j else 0 := by
  rw [← sum_bands ⌊R⌋₊ (upto R) id f]
  apply sum_congr rfl
  intro D hD
  rw [← sum_filter]
  apply sum_congr _ (fun _ _ ↦ rfl)
  ext j
  by_cases hj : j ∈ upto R
  · obtain ⟨hlo,hhi⟩ := mem_Icc.mp hj
    simp [hj, base_eq_iff hlo hhi hD]
  · simp [hj]

lemma form_blocks (R : ℕ → ℝ) (X Y : ℝ) (a b : ℕ → ℂ) :
    form R X Y a b =
      ∑ M ∈ bands ⌊X⌋₊, ∑ N ∈ bands ⌊Y⌋₊,
        block (fun d ↦ (R d : ℂ)) M N (restrict X a) (restrict Y b) := by
  rw [form, sum_upto]
  apply sum_congr rfl
  intro M _
  unfold block
  rw [sum_comm (s := bands ⌊Y⌋₊)]
  apply sum_congr rfl
  intro m _
  by_cases hm : m ∈ upto X
  · simp only [hm, ↓reduceIte]
    rw [sum_upto]
    simp [restrict, hm, mul_ite, ite_mul]
  · simp [hm, restrict]

lemma block_sub (R R' : ℕ → ℂ) (M N : ℕ) (a b : ℕ → ℂ) :
    block R M N a b - block R' M N a b = block (fun d ↦ R d - R' d) M N a b := by
  simp only [block, mul_sub, sum_sub_distrib]

private lemma box_card (M : ℕ) : (box M).card = M := by
  rw [box, Nat.card_Ico]; omega

private lemma block_error {M N : ℕ} (hM : 1 ≤ M) (hN : 1 ≤ N)
    {R : ℕ → ℂ} {A : ℝ} (hA : 0 ≤ A)
    (hr : ∀ m ∈ box M, ∀ n ∈ box N, ‖R (m*n)‖ ≤ A / ((m*n:ℕ):ℝ))
    {a b : ℕ → ℂ} (ha : UnitCoeffs a) (hb : UnitCoeffs b) :
    ‖block R M N a b‖ ≤ A := by
  have hm0 : 0 < (M:ℝ) := by exact_mod_cast hM
  have hn0 : 0 < (N:ℝ) := by exact_mod_cast hN
  calc
    _ ≤ ∑ _m ∈ box M, ∑ _n ∈ box N, A / ((M:ℝ)*N) := by
      apply norm_sum_le_of_le
      intro m hm
      apply norm_sum_le_of_le
      intro n hn
      rw [norm_mul, norm_mul]
      have hD : (M:ℝ)*N ≤ ((m*n:ℕ):ℝ) := by
        rw [Nat.cast_mul]
        exact_mod_cast Nat.mul_le_mul (mem_Ico.mp hm).1 (mem_Ico.mp hn).1
      calc
        _ ≤ 1 * 1 * ‖R (m*n)‖ := by gcongr <;> [exact ha m; exact hb n]
        _ ≤ _ := by
          rw [one_mul, one_mul]
          exact (hr m hm n hn).trans (div_le_div_of_nonneg_left hA (by positivity) hD)
    _ = _ := by
      simp only [sum_const, nsmul_eq_mul, box_card]
      field_simp

lemma limitM_le {T η : ℝ} (ht : 1 ≤ T) (hη : 0 < η) : limitM T η ≤ T :=
  (Real.rpow_le_rpow_of_exponent_le ht (by linarith : 1-2*η ≤ (1:ℝ))).trans_eq (Real.rpow_one T)

lemma limitN_le {T η : ℝ} (ht : 1 ≤ T) (hη : 0 < η) : limitN T η ≤ T :=
  (Real.rpow_le_rpow_of_exponent_le ht (by linarith : 1/3-6*η ≤ (1:ℝ))).trans_eq (Real.rpow_one T)

theorem block_truncation {W : ℝ → ℝ} (hs : ContDiff ℝ ∞ W) (hc : HasCompactSupport W)
    {η : ℝ} (hη : 0 < η) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ T : ℝ, 1 ≤ T → ∀ M N : ℕ, 1 ≤ M → 1 ≤ N →
      (M:ℝ) ≤ limitM T η → (N:ℝ) ≤ limitN T η →
      ∀ a b : ℕ → ℂ, UnitCoeffs a → UnitCoeffs b →
      ‖block (fun d ↦ (discrepancy W T d : ℂ)) M N a b -
        block (fun d ↦ trunc W T d ⌊height T η M N⌋₊) M N a b‖ ≤ A := by
  obtain ⟨A,hA,htr⟩ := truncated_error hs hc hη
  refine ⟨A,hA,?_⟩
  intro T ht M N hM hN hm hn a b ha hb
  rw [block_sub]
  apply block_error hM hN hA _ ha hb
  intro m hm' n hn'
  have hm1 : 0 < m := hM.trans (mem_Ico.mp hm').1
  have hn1 : 0 < n := hN.trans (mem_Ico.mp hn').1
  have ht0 := zero_lt_one.trans_le ht
  have hp : 0 < T^(1-η) := by positivity
  have hmn : ((m*n:ℕ):ℝ) ≤ 4*(M:ℝ)*N := by
    have hmn' : m*n ≤ 2*M*(2*N) :=
      Nat.mul_le_mul (mem_Ico.mp hm').2.le (mem_Ico.mp hn').2.le
    rw [show (4:ℝ)*M*N = 2*M*(2*N) by ring]
    exact_mod_cast hmn'
  apply htr T ht (m*n) (Nat.mul_pos hm1 hn1) (height T η M N) (by unfold height; positivity)
  · refine hmn.trans ?_
    rw [sq]
    calc
      _ ≤ 4*T*T := by
        gcongr
        · exact hm.trans (limitM_le ht hη)
        · exact hn.trans (limitN_le ht hη)
      _ = _ := by ring
  · refine hmn.trans_eq ?_
    unfold height
    field_simp

/-- The S estimate may be used with no lower bound on height, because
the sum is literally empty when the height is less than one. -/
theorem blocks_estimate (hS : SBound) {W : ℝ → ℝ} (hs : ContDiff ℝ ∞ W)
    (hc : HasCompactSupport W) {η δ : ℝ} (hη : 0 < η) (hη' : η < 1/100)
    (hδ : 0 < δ) (hδ' : δ < η/8) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ T : ℝ in atTop,
      ∀ M N : ℕ, 1 ≤ M → 1 ≤ N →
      (M:ℝ) ≤ limitM T η → (N:ℝ) ≤ limitN T η →
      ∀ a b : ℕ → ℂ, UnitCoeffs a → UnitCoeffs b →
      ‖block (fun d ↦ (discrepancy W T d : ℂ)) M N a b‖ ≤ B * T^(1-δ) := by
  obtain ⟨A,hA,htr⟩ := block_truncation hs hc hη
  have hμ : 0 ≤ ∫ v : ℝ, |W v| := integral_nonneg fun _ ↦ abs_nonneg _
  refine ⟨1 + A + 2 * ∫ v : ℝ, |W v|, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ), eventual_phase hc, hS η hη hη' δ hδ hδ']
    with T ht hphase hT
  intro M N hM hN hm hn a b ha hb
  have ht0 := zero_lt_one.trans_le ht
  have hs' : ∀ v, W v ≠ 0 → ∀ a b, UnitCoeffs a → UnitCoeffs b →
      ‖S M N ⌊height T η M N⌋₊ (T^2+T*v) a b‖ ≤ (M:ℝ)*N*T^(-δ) := by
    intro v hv a' b' ha' hb'
    by_cases hH : 1 ≤ height T η M N
    · exact hT M N hM hN hm hn hH _ (hphase v hv).1 (hphase v hv).2 _ _ ha' hb'
    · rw [Nat.floor_eq_zero.mpr (lt_of_not_ge hH)]
      simp [S]
      positivity
  have h1 := htr T ht M N hM hN hm hn a b ha hb
  have h2 := trunc_bound hs.continuous hc ht0 hM hN _ hs' ha hb
  have hone : 1 ≤ T^(1-δ) := Real.one_le_rpow ht (by linarith)
  rw [add_mul]
  apply le_trans (norm_le_norm_sub_add _ (block (fun d ↦ trunc W T d ⌊height T η M N⌋₊)
    M N a b))
  exact add_le_add (h1.trans (by nlinarith)) h2

end RootSieve.Initial
