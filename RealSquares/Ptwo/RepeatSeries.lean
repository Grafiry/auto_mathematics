import Ptwo.RepeatTheta

/-! Partial summation for any finite prime subset bounded below by b.
The subtracted left endpoint saves θ(b-1)/b². -/
noncomputable section
open Finset Real Chebyshev
open scoped BigOperators
namespace Ptwo.Repeat

private def cum (A : Finset ℕ) (n : ℕ) : ℝ := ∑ p ∈ A with p ≤ n, Real.log p
private def part (A : Finset ℕ) (n : ℕ) : ℝ :=
  ∑ p ∈ A with p ≤ n, Real.log p / (p:ℝ)^2

private lemma cum_le {A : Finset ℕ} {b : ℕ} (hb : 1 ≤ b)
    (hA : ∀ p ∈ A, p.Prime ∧ b ≤ p) {n : ℕ} (hn : b ≤ n) :
    cum A n ≤ 1.3863*n - theta (b-1:ℕ) := by
  let B := A.filter (· ≤ n)
  let C := (b-1).primesLE
  have hD : Disjoint B C := by
    apply disjoint_left.mpr
    intro p hp hc
    have := (hA p (mem_filter.mp hp).1).2
    have := (Nat.mem_primesLE.mp hc).1
    omega
  have hsub : B ∪ C ⊆ n.primesLE := by
    intro p hp
    rcases mem_union.mp hp with h|h
    · exact Nat.mem_primesLE.mpr ⟨(mem_filter.mp h).2,(hA p (mem_filter.mp h).1).1⟩
    · exact Nat.primesLE_mono (by omega : b-1 ≤ n) h
  rw [le_sub_iff_add_le,theta_eq_sum_primesLE_log]
  calc
    _ = ∑ p ∈ B ∪ C, Real.log p := (sum_union hD).symm
    _ ≤ ∑ p ∈ n.primesLE, Real.log p := sum_le_sum_of_subset_of_nonneg hsub
      (fun p hp _ ↦ Real.log_nonneg (by exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_le))
    _ ≤ _ := by
      rw [← theta_eq_sum_primesLE_log]
      exact (theta_le_log4_mul_x (Nat.cast_nonneg _)).trans
        (mul_le_mul_of_nonneg_right log4_le (Nat.cast_nonneg _))

private lemma part_step (A : Finset ℕ) (n : ℕ) :
    part A (n+1) - cum A (n+1)/((n+1:ℕ):ℝ)^2 =
      part A n - cum A n/((n+1:ℕ):ℝ)^2 := by
  simp only [part,cum,sum_div,← sum_sub_distrib]
  rw [← sum_filter_of_ne (p:=fun p ↦ p ≤ n)]
  · rw [filter_filter]
    apply sum_congr _ (fun _ _ ↦ rfl)
    ext p
    simp only [mem_filter]
    exact and_congr_right fun _ ↦ and_iff_right_of_imp fun h ↦ h.trans (Nat.le_succ _)
  · intro p hp h
    have hpn := (mem_filter.mp hp).2
    by_contra! hn
    have he : p = n+1 := by omega
    exact h (by rw [he];ring)

private lemma inverse_step {u : ℝ} (hu : 0 < u) :
    u*(1/u^2-1/(u+1)^2) ≤ 2*(1/u-1/(u+1)) := by
  field_simp
  nlinarith

private lemma partial_bound {A : Finset ℕ} {b : ℕ} (hb : 1 ≤ b)
    (hA : ∀ p ∈ A, p.Prime ∧ b ≤ p) (n : ℕ) (hn : b ≤ n) :
    part A n - cum A n/(n:ℝ)^2 ≤ 2*1.3863*(1/(b:ℝ)-1/(n:ℝ)) -
      theta (b-1:ℕ) * (1/(b:ℝ)^2-1/(n:ℝ)^2) := by
  induction n,hn using Nat.le_induction with
  | base =>
    have he : part A b = cum A b/(b:ℝ)^2 := by
      rw [part,cum,sum_div]
      apply sum_congr rfl
      intro p hp
      have hle := (mem_filter.mp hp).2
      rw [le_antisymm hle (hA p (mem_filter.mp hp).1).2]
    rw [he]
    simp
  | succ n hn ih =>
    have hn0 : 0 < (n:ℝ) := by exact_mod_cast hb.trans hn
    have hg : 0 ≤ 1/(n:ℝ)^2-1/((n:ℝ)+1)^2 := by
      apply sub_nonneg.mpr
      exact one_div_le_one_div_of_le (by positivity) (by gcongr;linarith)
    have ht := mul_le_mul_of_nonneg_right (cum_le hb hA hn) hg
    rw [part_step,Nat.cast_add_one]
    linear_combination ih + ht + 1.3863 * (inverse_step hn0)

lemma prime_tail_nat {A : Finset ℕ} {b : ℕ} (hb : 23 ≤ b)
    (hA : ∀ p ∈ A, p.Prime ∧ b ≤ p) :
    (∑ p ∈ A, Real.log p / (p:ℝ)^2) ≤ (2.2726 + 0.5/b) / b := by
  let n := b + A.sup id
  have hbn : b ≤ n := Nat.le_add_right _ _
  have hb1 : 1 ≤ b := by omega
  have hb0 : 0 < (b:ℝ) := by exact_mod_cast hb1
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast hb1.trans hbn
  have he : (∑ p ∈ A, Real.log p / (p:ℝ)^2) = part A n := by
    unfold part
    rw [filter_true_of_mem]
    exact fun p hp ↦ (show p ≤ A.sup id from le_sup (f:=id) hp).trans (Nat.le_add_left _ _)
  have hθ := theta_lower (n:=b-1) (by omega)
  rw [Nat.cast_sub hb1,Nat.cast_one] at hθ
  have hcum := div_le_div_of_nonneg_right (cum_le hb1 hA hbn) (sq_nonneg (n:ℝ))
  have hc : (n:ℝ)/n^2 = 1/(n:ℝ) := by field_simp
  have hθ' := div_le_div_of_nonneg_right hθ (sq_nonneg (b:ℝ))
  have hmain : part A n ≤ 2*1.3863*(1/(b:ℝ)) - 1.3863*(1/(n:ℝ)) -
      theta (b-1:ℕ)/(b:ℝ)^2 := by
    linear_combination partial_bound hb1 hA n hbn + hcum + 1.3863*hc
  rw [Nat.cast_sub hb1,Nat.cast_one] at hmain
  rw [he]
  have haux : part A n ≤ 2*1.3863*(1/(b:ℝ)) - ((b:ℝ)-1)/2 / (b:ℝ)^2 := by
    linarith only [hmain,hθ',
      show 0 ≤ 1/(n:ℝ) by positivity]
  exact haux.trans_eq (by field_simp;ring)

lemma prime_tail {A : Finset ℕ} {Z C : ℝ} (hz : 23 ≤ Z)
    (hA : ∀ p ∈ A, p.Prime ∧ Z ≤ (p:ℝ)) (hc : 2.2726 + 0.5/Z ≤ C) :
    (∑ p ∈ A, Real.log p / (p:ℝ)^2) ≤ C/(Z-1) := by
  have hb : 23 ≤ ⌈Z⌉₊ := by
    exact_mod_cast hz.trans (Nat.le_ceil Z)
  have hz0 : 0 < Z := by linarith
  have hc0 : 0 ≤ C := le_trans (by positivity) hc
  refine (prime_tail_nat (A:=A) hb (fun p hp ↦
    ⟨(hA _ hp).1,Nat.ceil_le.mpr (hA _ hp).2⟩)).trans ?_
  refine div_le_div₀ hc0 ?_ (by linarith) (by linarith [Nat.le_ceil Z])
  exact le_trans (add_le_add_right
    (div_le_div_of_nonneg_left (by norm_num) hz0 (Nat.le_ceil Z)) _) hc

end Ptwo.Repeat
