import SqrtBound.SieveWeights
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
A smooth majorant with controlled support.  The exact finite sums over
positive integers recover the two-sided sum defining `discrepancy`, and
the prime-counting difference is bounded with its given endpoints.
-/

noncomputable section
open Filter MeasureTheory
open scoped BigOperators Topology ContDiff
namespace RootSieve.Sieve

structure Cover (W : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ W
  compact : HasCompactSupport W
  nonneg : ∀ x, 0 ≤ W x
  one : ∀ x, 0 ≤ x → x ≤ 1 → W x = 1
  outside : ∀ x, x ≤ -1 ∨ 2 ≤ x → W x = 0
  mass_pos : 0 < ∫ x : ℝ, W x

theorem exists_cover {τ : ℝ} (hτ : 0 < τ) (hτ' : τ < 1) :
    ∃ W : ℝ → ℝ, Cover W ∧ (∫ x : ℝ, W x) ≤ 1 + τ := by
  let f : ContDiffBump ((1:ℝ)/2) := ⟨1/2, (1+τ)/2, by norm_num, by linarith⟩
  refine ⟨f, ⟨f.contDiff, f.hasCompactSupport, fun _ ↦ f.nonneg, ?_, ?_, f.integral_pos⟩, ?_⟩
  · intro x hx hx'
    apply f.one_of_mem_closedBall
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
    change -((1:ℝ)/2) ≤ _ ∧ _ ≤ (1:ℝ)/2
    constructor <;> linarith
  · intro x hx
    apply f.zero_of_le_dist
    rw [Real.dist_eq]
    change (1+τ)/2 ≤ |x - 1/2|
    rcases hx with hx | hx
    · linarith [neg_le_abs (x - 1/2)]
    · linarith [le_abs_self (x - 1/2)]
  · refine (f.integral_le_measure_closedBall volume).trans ?_
    rw [Real.volume_real_closedBall f.rOut_pos.le]
    change 2 * ((1+τ)/2) ≤ 1+τ
    linarith

def window (T : ℝ) : Finset ℕ := upto (T^2 + 2*T)

def weight (W : ℝ → ℝ) (T : ℝ) (j : ℕ) : ℝ := W (((j:ℝ) - T^2) / T)

lemma window_pos {T : ℝ} (j : ℕ) (hj : j ∈ window T) : 0 < j :=
  (Finset.mem_Icc.mp hj).1

private lemma mem_window {T : ℝ} {j : ℕ} (hT : 1 ≤ T)
    (hj : T^2 < (j:ℝ)) (hj' : (j:ℝ) ≤ T^2 + T) : j ∈ window T := by
  have hp : 0 < (j:ℝ) := lt_of_le_of_lt (sq_nonneg T) hj
  apply Finset.mem_Icc.mpr
  exact ⟨by exact_mod_cast hp, Nat.le_floor (by linarith)⟩

private lemma weight_one {T : ℝ} {j : ℕ} {W : ℝ → ℝ}
    (hW : Cover W) (hT : 1 ≤ T) (hj : T^2 < (j:ℝ)) (hj' : (j:ℝ) ≤ T^2 + T) :
    weight W T j = 1 := by
  apply hW.one
  · exact div_nonneg (by linarith) (by linarith)
  · rw [div_le_one (by linarith : 0 < T)]
    linarith

lemma weight_mass {W : ℝ → ℝ} (hW : Cover W) {T : ℝ} (hT : 1 ≤ T) :
    0 < ∑ j ∈ window T, weight W T j := by
  let j := ⌊T^2⌋₊ + 1
  have hj : T^2 < (j:ℝ) := by
    simpa [j] using Nat.lt_floor_add_one (T^2)
  have hj' : (j:ℝ) ≤ T^2 + T := by
    rw [show (j:ℝ) = (⌊T^2⌋₊:ℝ)+1 from Nat.cast_add_one _]
    linarith [Nat.floor_le (sq_nonneg T)]
  exact Finset.sum_pos' (fun i _ ↦ hW.nonneg _)
    ⟨j, mem_window hT hj hj', by rw [weight_one hW hT hj hj']; norm_num⟩

/-- Injective reindexing works even before choosing any smooth weight. -/
private lemma sum_multiples (S : Finset ℕ) (g : ℤ → ℝ)
    (hneg : ∀ j : ℤ, j ≤ 0 → g j = 0) (hS : ∀ j : ℕ, j ∉ S → g j = 0)
    (d : ℕ) (hd : 0 < d) :
    (∑' k : ℤ, g ((d:ℤ) * k)) = ∑ j ∈ S, g j * hit j d := by
  let f : ℤ → ℝ := fun j ↦ if (d:ℤ) ∣ j then g j else 0
  have hi : Function.Injective (fun k : ℤ ↦ (d:ℤ) * k) :=
    fun _ _ h ↦ mul_left_cancel₀ (by exact_mod_cast hd.ne') h
  have hdi : Function.support f ⊆ Set.range (fun k : ℤ ↦ (d:ℤ) * k) := by
    intro j hj
    by_cases h : (d:ℤ) ∣ j
    · obtain ⟨k, hk⟩ := h
      exact ⟨k, hk.symm⟩
    · exact False.elim (hj (by simp [f, h]))
  have hni : Function.support f ⊆ Set.range (fun k : ℕ ↦ (k:ℤ)) := by
    intro j hj
    have h : 0 < j := by
      by_contra! hn
      exact hj (by simp [f, hneg j hn])
    exact ⟨j.toNat, Int.toNat_of_nonneg h.le⟩
  have hc : Function.Injective (fun k : ℕ ↦ (k:ℤ)) := Int.ofNat_injective
  calc
    _ = ∑' k : ℤ, f ((d:ℤ) * k) := by simp [f]
    _ = ∑' j : ℤ, f j := hi.tsum_eq hdi
    _ = ∑' j : ℕ, f (j:ℤ) := (hc.tsum_eq hni).symm
    _ = ∑ j ∈ S, f (j:ℤ) := tsum_eq_sum fun j hj ↦ by simp [f, hS j hj]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j _
      simp [f, hit, Int.natCast_dvd_natCast, mul_ite]

lemma weightedRem_eq_discrepancy {W : ℝ → ℝ} (hW : Cover W) {T : ℝ} (hT : 1 ≤ T)
    (d : ℕ) (hd : 0 < d) :
    weightedRem (window T) (weight W T) (T * ∫ x : ℝ, W x) d = discrepancy W T d := by
  let g : ℤ → ℝ := fun j ↦ W (((j:ℝ)-T^2)/T)
  have ht : 0 < T := by linarith
  have hneg : ∀ j : ℤ, j ≤ 0 → g j = 0 := by
    intro j hj
    apply hW.outside
    left
    rw [div_le_iff₀ ht]
    have hc : (j:ℝ) ≤ 0 := by exact_mod_cast hj
    nlinarith
  have hs : ∀ j : ℕ, j ∉ window T → g j = 0 := by
    intro j hj
    by_cases hj0 : j = 0
    · exact hneg _ (by simp [hj0])
    have hu : T^2+2*T < (j:ℝ) := by
      by_contra! hle
      exact hj (Finset.mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr hj0, Nat.le_floor hle⟩)
    apply hW.outside
    right
    rw [le_div_iff₀ ht, Int.cast_natCast]
    linarith
  have hs' := sum_multiples (window T) g hneg hs d hd
  simp only [g, Int.cast_mul, Int.cast_natCast] at hs'
  rw [weightedRem, discrepancy, hs']
  unfold weight
  ring

private lemma sift_nonneg (y : ℝ) (j : ℕ) : 0 ≤ sift y j := by
  unfold sift
  split <;> norm_num

private lemma sift_prime {y : ℝ} {j : ℕ} (hj : j.Prime) (hy : y ≤ (j:ℝ)) :
    sift y j = 1 := by
  have h : ∀ p ∈ smallPrimes y, ¬ p ∣ j := by
    intro p hp hdiv
    obtain ⟨hlt, hprime⟩ := mem_smallPrimes.mp hp
    have heq := (Nat.prime_dvd_prime_iff_eq hprime hj).mp hdiv
    exact (not_lt_of_ge hy) (heq ▸ hlt)
  simp [sift]
  exact h

/-- The left endpoint is excluded, the right endpoint included. -/
theorem prime_count_le {W : ℝ → ℝ} (hW : Cover W) {T y : ℝ} (hT : 1 ≤ T) (hy : y ≤ T^2) :
    (Nat.primeCounting ⌊T^2 + T⌋₊ : ℝ) - Nat.primeCounting ⌊T^2⌋₊ ≤
      ∑ j ∈ window T, weight W T j * sift y j := by
  let A := Nat.primesLE ⌊T^2⌋₊
  let B := Nat.primesLE ⌊T^2 + T⌋₊
  have hsub : A ⊆ B := Nat.primesLE_mono (Nat.floor_mono (by linarith))
  have hmem : ∀ j ∈ B \ A, j.Prime ∧ T^2 < (j:ℝ) ∧ (j:ℝ) ≤ T^2 + T := by
    intro j hj
    obtain ⟨hB, hA⟩ := Finset.mem_sdiff.mp hj
    obtain ⟨hhi, hp⟩ := Nat.mem_primesLE.mp hB
    refine ⟨hp, ?_, ?_⟩
    · by_contra! hle
      exact hA (Nat.mem_primesLE.mpr ⟨Nat.le_floor hle, hp⟩)
    · exact (Nat.cast_le.mpr hhi).trans (Nat.floor_le (by nlinarith : 0 ≤ T^2 + T))
  have hwindow : B \ A ⊆ window T :=
    fun j hj ↦ mem_window hT (hmem j hj).2.1 (hmem j hj).2.2
  calc
    _ = ((B \ A).card : ℝ) := by
      rw [Finset.card_sdiff_of_subset hsub, Nat.cast_sub (Finset.card_le_card hsub)]
      simp only [A, B, Nat.primesLE_card_eq_primeCounting]
    _ = ∑ j ∈ B \ A, weight W T j * sift y j := by
      have he : (∑ _j ∈ B \ A, (1:ℝ)) = ((B \ A).card : ℝ) := by simp
      rw [← he]
      apply Finset.sum_congr rfl
      intro j hj
      obtain ⟨hp, hlo, hhi⟩ := hmem j hj
      rw [weight_one hW hT hlo hhi, sift_prime hp (hy.trans hlo.le), one_mul]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hwindow
      (fun _ _ _ ↦ mul_nonneg (hW.nonneg _) (sift_nonneg _ _))

end RootSieve.Sieve
