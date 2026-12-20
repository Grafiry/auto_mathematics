import Ptwo.LocalRows
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime

/-! A cubic bound for the error multiplier, and a stronger relative bound
if the denominator contains any prime at least 29. -/
noncomputable section
open Finset
open scoped BigOperators
namespace Ptwo.Local

private lemma prime_product_bound {S T : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    (f : ℕ → ℝ) (hf : ∀ p, 0 ≤ f p) (hT : ∀ p ∈ T, 1 ≤ f p)
    (hlarge : ∀ p, p.Prime → p ∉ T → f p ≤ 1) :
    ∏ p ∈ S, f p ≤ ∏ p ∈ T, f p := by
  calc
    _ ≤ ∏ p ∈ S, if p ∈ T then f p else 1 := by
      apply prod_le_prod (fun p _ ↦ hf p)
      intro p hp
      split
      · exact le_rfl
      · rename_i hn
        exact hlarge p (hS p hp) hn
    _ ≤ _ := by
      rw [← prod_filter]
      exact prod_le_prod_of_subset_of_one_le (fun _ h ↦ (mem_filter.mp h).2)
        (fun p _ ↦ hf p) (fun p hp _ ↦ hT p hp)

private lemma grow_le {p : ℕ} {t : ℝ} (ht : 0 < t) (h : t ≤ (p:ℝ)) :
    grow p ≤ 2+2/t+1/t^2 := by
  unfold grow
  gcongr

theorem growth_cube {d : ℕ} (hd : Squarefree d) : growth d ^ 3 ≤ 9^3 * (d:ℝ) := by
  let T : Finset ℕ := {2,3,5,7}
  let f : ℕ → ℝ := fun p ↦ grow p ^ 3 / p
  have hf : ∀ p, 0 ≤ f p := fun p ↦ div_nonneg (pow_nonneg (grow_pos p).le _) (by positivity)
  have hT : ∀ p ∈ T, 1 ≤ f p := by
    intro p hp
    simp only [T,mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl <;> norm_num [f,grow]
  have hlarge : ∀ p, p.Prime → p ∉ T → f p ≤ 1 := by
    intro p hp hn
    have h11 : 11 ≤ p := by
      by_contra! h
      interval_cases p <;> norm_num [T] at hn <;> norm_num at hp
    have h11' : (11:ℝ) ≤ p := by exact_mod_cast h11
    have hu := grow_le (by norm_num : (0:ℝ) < 11) h11'
    rw [show f p = grow p ^ 3 / p from rfl, div_le_one (by linarith : 0 < (p:ℝ))]
    exact (pow_le_pow_left₀ (grow_pos p).le hu 3).trans (le_trans (by norm_num) h11')
  have hprod := prime_product_bound
    (S := d.primeFactors) (fun p hp ↦ (Nat.mem_primeFactors.mp hp).1) f hf hT hlarge
  have hsmall : (∏ p ∈ T, f p) ≤ 9^3 := by norm_num [T,f,grow]
  have haux := hprod.trans hsmall
  unfold f at haux
  rw [prod_div_distrib,prod_pow,
    show (∏ p ∈ d.primeFactors, (p:ℝ)) = d from euler_id hd,
    div_le_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero hd.ne_zero : 0 < (d:ℝ))] at haux
  exact haux

theorem growth_large_prime {d p : ℕ} (hd : Squarefree d) (hp : p ∈ d.primeFactors)
    (hp' : 29 ≤ p) : 400*growth d ≤ 49*d := by
  let f : ℕ → ℝ := fun q ↦ grow q / q
  have hf : ∀ q, 0 ≤ f q := fun q ↦ div_nonneg (grow_pos q).le (by positivity)
  have hlarge : ∀ q, Nat.Prime q → q ∉ ({2}:Finset ℕ) → f q ≤ 1 := by
    intro q hq hn
    have h3 : 3 ≤ q := by
      simp only [mem_singleton] at hn
      have h := hq.two_le
      omega
    have h3' : (3:ℝ) ≤ q := by exact_mod_cast h3
    exact (div_le_one (show 0 < (q:ℝ) by linarith)).mpr
      ((grow_le (by norm_num : (0:ℝ) < 3) h3').trans (le_trans (by norm_num) h3'))
  have hT : ∀ q ∈ ({2}:Finset ℕ), 1 ≤ f q := by
    intro q hq
    rw [mem_singleton] at hq
    rw [hq]
    norm_num [f,grow]
  have hprod : ∏ q ∈ d.primeFactors.erase p, f q ≤ 13/8 :=
    (prime_product_bound (fun q hq ↦ (Nat.mem_primeFactors.mp (mem_of_mem_erase hq)).1)
      f hf hT hlarge).trans_eq (by norm_num [f,grow])
  have hp29 : (29:ℝ) ≤ p := by exact_mod_cast hp'
  have hfp : f p ≤ 2.1/29 := by
    have h := grow_le (by norm_num : (0:ℝ) < 29) hp29
    exact (div_le_div_of_nonneg_left (grow_pos p).le (by norm_num) hp29).trans
      (div_le_div_of_nonneg_right (h.trans (by norm_num)) (by norm_num))
  have hmul := mul_le_mul hprod hfp (hf p) (by norm_num)
  rw [prod_erase_mul _ _ hp] at hmul
  unfold f at hmul
  rw [prod_div_distrib,show (∏ q ∈ d.primeFactors, (q:ℝ)) = d from euler_id hd,
    div_le_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero hd.ne_zero : 0 < (d:ℝ))] at hmul
  unfold growth euler
  linarith [Nat.cast_nonneg (α:=ℝ) d]

lemma medium_rows {d M : ℕ} (hd : Squarefree d)
    (h : 400 * growth d ≤ 49 * (M:ℝ)) : rowSum d M ≤ 0.415 * (M:ℝ)^3 := by
  have herror := (abs_le.mp (rowSum_error hd M (by positivity))).2
  rw [Nat.floor_natCast] at herror
  linarith [mul_le_mul_of_nonneg_right h (sq_nonneg (M:ℝ))]

lemma large_rows {d M : ℕ} (hd : Squarefree d) (hdM : d ≤ M) (hM : 8000 ≤ M) :
    rowSum d M ≤ 0.35 * (M:ℝ)^3 := by
  have hM' : (8000:ℝ) ≤ M := by exact_mod_cast hM
  have h : 40 * growth d ≤ (M:ℝ) := by
    apply (pow_le_pow_iff_left₀ (mul_nonneg (by norm_num) (growth_pos d).le)
      (Nat.cast_nonneg M) (by norm_num : 3 ≠ 0)).mp
    have h1 : growth d^3 ≤ 9^3*(M:ℝ) :=
      (growth_cube hd).trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hdM) (by norm_num))
    have h2 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hM' 2)
      (Nat.cast_nonneg (α:=ℝ) M)
    linarith
  have herror := (abs_le.mp (rowSum_error hd M (by positivity))).2
  rw [Nat.floor_natCast] at herror
  linarith [mul_le_mul_of_nonneg_right h (sq_nonneg (M:ℝ))]

end Ptwo.Local
