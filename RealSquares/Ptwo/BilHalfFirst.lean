import Ptwo.BilHalfDefs
import Ptwo.BilNorm

/-! The first absolute moment of the denominator coefficients even admits
one full power of d/R. We use the half power common to both moments. -/
noncomputable section
open Finset
open scoped BigOperators
namespace Ptwo.Bil
open Local

variable {S : Finset ℕ} {R : ℝ}

lemma halfNorm_nonneg (R : ℝ) (S : Finset ℕ) (y : ℕ → ℝ) :
    0 ≤ halfNorm R S y := sum_nonneg fun _ _ ↦ by positivity

lemma halfNorm_le (hR : 0 < R) (hS : Support S R) (y : ℕ → ℝ) :
    halfNorm R S y ≤ sqNorm S y := by
  apply sum_le_sum
  intro d hd
  apply mul_le_of_le_one_right (by positivity)
  apply Real.sqrt_le_iff.mpr
  exact ⟨zero_le_one, by rw [one_pow]; exact (div_le_one hR).mpr (hS d hd).2⟩

lemma totient_ratio_sum (hR : 0 ≤ R) (hS : Support S R) :
    ∑ d ∈ S, (d:ℝ)/d.totient ≤ 2 * R := by
  let T := (range (⌊R⌋₊+1)).filter Nat.Prime
  let D := ∏ p ∈ T, p
  have hT : ∀ p ∈ T, p.Prime := fun p hp ↦ (mem_filter.mp hp).2
  have hD : Squarefree D := sf_prod_primes hT
  have hdD : ∀ d ∈ S, d ∣ D := by
    intro d hd
    have hsub : d.primeFactors ⊆ T := by
      intro p hp
      obtain ⟨hprime,hdiv,_⟩ := Nat.mem_primeFactors.mp hp
      have hle := (Nat.le_of_dvd (hS.pos hd) hdiv).trans (Nat.le_floor (hS d hd).2)
      exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hle),hprime⟩
    rw [← Nat.prod_primeFactors_of_squarefree (hS d hd).1]
    exact prod_dvd_prod_of_subset _ _ _ hsub
  have hr (d : ℕ) (hd : d ∈ S) :
      (d:ℝ)/d.totient = ∑ r ∈ D.divisors, if r ∣ d then 1/(r.totient:ℝ) else 0 := by
    have hset : D.divisors.filter (· ∣ d) = d.divisors := by
      ext r
      simp only [mem_filter,Nat.mem_divisors]
      exact ⟨fun h ↦ ⟨h.2,(hS d hd).1.ne_zero⟩,
        fun h ↦ ⟨⟨h.1.trans (hdD d hd), hD.ne_zero⟩,h.1⟩⟩
    rw [← sum_filter,hset,reciprocal_identity (hS d hd).1]
  calc
    _ = ∑ d ∈ S, ∑ r ∈ D.divisors, if r ∣ d then 1/(r.totient:ℝ) else 0 := sum_congr rfl hr
    _ ≤ (∑ r ∈ D.divisors, 1/((r:ℝ)*r.totient)) * R := by
      rw [sum_comm,sum_mul]
      apply sum_le_sum
      intro r hr'
      have hr0 := Nat.pos_of_mem_divisors hr'
      rw [← sum_filter,sum_const,nsmul_eq_mul]
      refine (mul_le_mul_of_nonneg_right (card_divisibles hR hS hr0) (by positivity :
        0 ≤ 1/(r.totient:ℝ))).trans_eq ?_
      simp only [div_eq_mul_inv,mul_inv_rev]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (sum_reciprocal hD) hR

lemma schwarz_full (hS : Support S R) (y : ℕ → ℝ) :
    (∑ d ∈ S, (d:ℝ)*|y d|)^2 ≤ (∑ d ∈ S, (d:ℝ)/d.totient) *
      ∑ d ∈ S, (d:ℝ)*d.totient*y d^2 := by
  let f := fun d : ℕ ↦ Real.sqrt d / Real.sqrt d.totient
  let g := fun d : ℕ ↦ |y d| * Real.sqrt d.totient * Real.sqrt d
  have he : (∑ d ∈ S, (d:ℝ)*|y d|) = ∑ d ∈ S, f d*g d := by
    apply sum_congr rfl
    intro d hd
    have hp : 0 < Real.sqrt d.totient := Real.sqrt_pos.mpr
      (by exact_mod_cast Nat.totient_pos.mpr (hS.pos hd))
    unfold f g
    calc
      _ = Real.sqrt d ^ 2 * |y d| := by rw [Real.sq_sqrt (by positivity)]
      _ = _ := by field_simp
  have h₁ : ∀ d, f d ^ 2 = (d:ℝ)/d.totient := by
    intro d
    unfold f
    rw [div_pow, Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
  have h₂ : ∀ d, g d ^ 2 = (d:ℝ)*d.totient*y d^2 := by
    intro d
    unfold g
    rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity),sq_abs]
    ring
  rw [he]
  simpa only [h₁,h₂] using sum_mul_sq_le_sq_mul_sq S f g

lemma full_le_half (hR : 0 < R) (hS : Support S R) (y : ℕ → ℝ) :
    (∑ d ∈ S, (d:ℝ)*d.totient*y d^2) ≤ R * halfNorm R S y := by
  rw [halfNorm,mul_sum]
  apply sum_le_sum
  intro d hd
  have hu := (div_le_one hR).mpr (hS d hd).2
  have he : (d:ℝ) ≤ Real.sqrt (d/R)*R :=
    (div_le_iff₀ hR).mp (Real.le_sqrt_of_sq_le
      (pow_le_of_le_one (by positivity) hu (by norm_num)))
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he
    (Nat.cast_nonneg d.totient)) (sq_nonneg (y d))).trans_eq (by ring)

theorem coeff_first_half (hR : 0 < R) (hS : Support S R) (y : ℕ → ℝ) :
    ∑ k ∈ keys S, (k:ℝ)*|coeff S y k| ≤ 2*R^2*halfNorm R S y := by
  calc
    _ ≤ ∑ k ∈ keys S, ∑ i ∈ fiber S k, (k:ℝ) * |wt i*val y i| := by
      apply sum_le_sum
      intro k _
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by positivity)
    _ ≤ (∑ d ∈ S, (d:ℝ) * |y d|)^2 := by
      rw [sum_keys' S (fun k i ↦ (k:ℝ)*|wt i * val y i|),sum_triples,sq,sum_mul]
      apply sum_le_sum
      intro d hd
      rw [mul_sum]
      apply sum_le_sum
      intro f hf
      have hm := (hS.parts hd hf).moment_one
      refine le_trans ?_ ((mul_le_mul_of_nonneg_right hm
        (show 0 ≤ |y d| * |y f| by positivity)).trans_eq (by ring))
      rw [sum_mul]
      apply sum_le_sum
      intro r _
      rw [abs_mul,abs_of_nonneg (wt_nonneg _),val_abs]
      unfold wt key
      dsimp only
      exact le_of_eq (by ring)
    _ ≤ 2*R*(R*halfNorm R S y) := (schwarz_full hS y).trans (mul_le_mul
      (totient_ratio_sum hR.le hS) (full_le_half hR hS y)
      (sum_nonneg fun _ _ ↦ by positivity) (by positivity))
    _ = _ := by ring

end Ptwo.Bil
