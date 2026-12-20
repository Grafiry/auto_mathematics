import Ptwo.LocalProduct
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime

/-! Reciprocal totient estimate for arbitrary squarefree supports. The
Euler product tail is bounded by a telescoping product over integers. -/
noncomputable section
open Finset
open scoped BigOperators
namespace Ptwo.Bil
open Local

def Support (S : Finset ℕ) (R : ℝ) : Prop := ∀ d ∈ S, Squarefree d ∧ (d:ℝ) ≤ R

lemma Support.pos {S : Finset ℕ} {R : ℝ} (h : Support S R) {d : ℕ} (hd : d ∈ S) :
    0 < d := Nat.pos_of_ne_zero (h d hd).1.ne_zero

lemma sf_prod_primes {T : Finset ℕ} (h : ∀ p ∈ T, p.Prime) :
    Squarefree (∏ p ∈ T, p) := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert p T hnp ih =>
    have hp := h p (mem_insert_self _ _)
    have hT : ∀ q ∈ T, q.Prime := fun q hq ↦ h q (mem_insert_of_mem hq)
    have hs := ih hT
    have hc : p.Coprime (∏ q ∈ T, q) := by
      apply hp.coprime_iff_not_dvd.mpr
      intro hdvd
      have hm := hp.mem_primeFactors hdvd hs.ne_zero
      rw [Nat.primeFactors_prod hT] at hm
      exact hnp hm
    rw [prod_insert hnp,Nat.squarefree_mul hc]
    exact ⟨hp.squarefree,hs⟩

lemma divisor_euler {d : ℕ} (hd : Squarefree d) (f : ℕ → ℝ) :
    (∑ r ∈ d.divisors, euler f r) = euler (fun p ↦ f p + 1) d := by
  simpa only [euler,prod_const_one,mul_one] using convolution f (fun _ ↦ 1) hd

lemma reciprocal_identity {d : ℕ} (hd : Squarefree d) :
    (∑ r ∈ d.divisors, 1/(r.totient:ℝ)) = (d:ℝ)/d.totient := by
  let f : ℕ → ℝ := fun p ↦ 1/((p:ℝ)-1)
  calc
    _ = ∑ r ∈ d.divisors, euler f r := by
      apply sum_congr rfl
      intro r hr
      rw [← euler_phi (hd.squarefree_of_dvd (Nat.dvd_of_mem_divisors hr))]
      unfold euler f
      rw [prod_div_distrib,prod_const_one]
    _ = _ := by
      rw [divisor_euler hd,← euler_id hd,← euler_phi hd]
      unfold euler f
      rw [← prod_div_distrib]
      apply prod_congr rfl
      intro p hp
      have hp1 : 1 < (p:ℝ) := by exact_mod_cast (Nat.mem_primeFactors.mp hp).1.one_lt
      have h0 : 0 < (p:ℝ)-1 := by linarith
      field_simp
      ring

def term (p : ℕ) : ℝ := 1/((p:ℝ)*(p-1))+1

lemma term_ge {p : ℕ} (hp : 1 ≤ p) : 1 ≤ term p := by
  have hp1 : (1:ℝ) ≤ p := by exact_mod_cast hp
  exact le_add_of_nonneg_left (one_div_nonneg.mpr (mul_nonneg (Nat.cast_nonneg p)
    (sub_nonneg.mpr hp1)))

private lemma term_tail {n : ℕ} (hn : 31 ≤ n) :
    ∏ p ∈ Icc 32 n, term p ≤ 31/30 * (((n:ℝ)-1)/n) := by
  induction n,hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have hn' : (31:ℝ) ≤ n := by exact_mod_cast hn
    have hn0 : 0 < (n:ℝ) := by linarith
    have hterm := zero_le_one.trans (term_ge (show 1 ≤ n+1 by omega))
    rw [prod_Icc_succ_top (by omega)]
    refine (mul_le_mul_of_nonneg_right ih hterm).trans ?_
    unfold term
    rw [Nat.cast_add_one,add_sub_cancel_right]
    field_simp
    nlinarith

private def small : Finset ℕ := {2,3,5,7,11,13,17,19,23,29,31}

lemma prime_product {T : Finset ℕ} (h : ∀ p ∈ T, p.Prime) :
    ∏ p ∈ T, term p ≤ 2 := by
  let n := 31 + T.sup id
  have hn : 31 ≤ n := Nat.le_add_right _ _
  have hs : ∀ p ∈ small, 1 ≤ p ∧ p ≤ 31 := by
    intro p hp
    simp [small] at hp
    omega
  have ht : T ⊆ small ∪ Icc 32 n := by
    intro p hp
    rw [mem_union,mem_Icc]
    by_cases hp' : 32 ≤ p
    · exact Or.inr ⟨hp',(show p ≤ T.sup id from le_sup (f:=id) hp).trans (Nat.le_add_left _ _)⟩
    · left
      have hpr := h p hp
      interval_cases p <;> norm_num [small] <;> norm_num at hpr
  have hd : Disjoint small (Icc 32 n) :=
    disjoint_left.mpr fun p hp hp' ↦ (by have := (hs p hp).2; have := (mem_Icc.mp hp').1; omega)
  have hprod : (∏ p ∈ small, term p) * (31/30) ≤ 2 := by
    norm_num [small,term]
  have htail : ∏ p ∈ Icc 32 n, term p ≤ 31/30 := by
    refine (term_tail hn).trans (mul_le_of_le_one_right (by norm_num) ?_)
    have hp : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
    rw [div_le_one hp]
    linarith
  calc
    _ ≤ ∏ p ∈ small ∪ Icc 32 n, term p := by
      refine prod_le_prod_of_subset_of_one_le ht
        (fun p hp ↦ zero_le_one.trans (term_ge (h p hp).one_le)) ?_
      intro p hp _
      apply term_ge
      rcases mem_union.mp hp with h1|h2
      · exact (hs p h1).1
      · exact le_trans (by norm_num) (mem_Icc.mp h2).1
    _ ≤ _ := by
      rw [prod_union hd]
      exact (mul_le_mul_of_nonneg_left htail (prod_nonneg
        fun p hp ↦ zero_le_one.trans (term_ge (hs p hp).1))).trans hprod

lemma sum_reciprocal {d : ℕ} (hd : Squarefree d) :
    ∑ r ∈ d.divisors, 1 / ((r:ℝ)*r.totient) ≤ 2 := by
  let f : ℕ → ℝ := fun p ↦ 1/((p:ℝ)*(p-1))
  calc
    _ = ∑ r ∈ d.divisors, euler f r := by
      apply sum_congr rfl
      intro r hr
      have h := hd.squarefree_of_dvd (Nat.dvd_of_mem_divisors hr)
      rw [← euler_id h,← euler_phi h]
      unfold euler f
      rw [prod_div_distrib,prod_const_one,prod_mul_distrib]
    _ ≤ _ := by
      rw [divisor_euler hd]
      exact prime_product (fun p hp ↦ (Nat.mem_primeFactors.mp hp).1)

lemma card_divisibles {R : ℝ} {S : Finset ℕ} (hR : 0 ≤ R) (hS : Support S R)
    {r : ℕ} (hr : 0 < r) : ((S.filter (r ∣ ·)).card:ℝ) ≤ R/r := by
  have h : (S.filter (r ∣ ·)).card ≤ (Icc 1 ⌊R/r⌋₊).card := by
    apply card_le_card_of_injOn (fun d ↦ d/r)
    · intro d hd
      obtain ⟨hd',hdiv⟩ := mem_filter.mp hd
      have hd0 := hS.pos hd'
      refine mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hd0 hdiv) hr, Nat.le_floor ?_⟩
      rw [le_div_iff₀ (by positivity), ← Nat.cast_mul,Nat.div_mul_cancel hdiv]
      exact (hS d hd').2
    · intro d hd f hf he
      have h1 := (mem_filter.mp hd).2
      have h2 := (mem_filter.mp hf).2
      exact (Nat.div_mul_cancel h1).symm.trans
        ((congrArg (fun n ↦ n*r) he).trans (Nat.div_mul_cancel h2))
  rw [Nat.card_Icc, Nat.add_sub_cancel] at h
  exact (Nat.cast_le.mpr h).trans (Nat.floor_le (by positivity))

lemma totient_sum {R : ℝ} {S : Finset ℕ} (hR : 0 ≤ R) (hS : Support S R) :
    ∑ d ∈ S, (d:ℝ)^2/d.totient ≤ 2 * R^2 := by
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
      (d:ℝ)^2/d.totient = ∑ r ∈ D.divisors, if r ∣ d then (d:ℝ)/r.totient else 0 := by
    have hset : D.divisors.filter (· ∣ d) = d.divisors := by
      ext r
      simp only [mem_filter,Nat.mem_divisors]
      exact ⟨fun h ↦ ⟨h.2,(hS d hd).1.ne_zero⟩,
        fun h ↦ ⟨⟨h.1.trans (hdD d hd), hD.ne_zero⟩,h.1⟩⟩
    rw [← sum_filter,hset,show (d:ℝ)^2/d.totient = d*((d:ℝ)/d.totient) by ring,
      ← reciprocal_identity (hS d hd).1,mul_sum]
    simp only [mul_one_div]
  calc
    _ = ∑ d ∈ S, ∑ r ∈ D.divisors, if r ∣ d then (d:ℝ)/r.totient else 0 := sum_congr rfl hr
    _ ≤ (∑ r ∈ D.divisors, 1/((r:ℝ)*r.totient)) * R^2 := by
      rw [sum_comm,sum_mul]
      apply sum_le_sum
      intro r hr'
      have hr0 := Nat.pos_of_mem_divisors hr'
      rw [← sum_filter]
      calc
        _ ≤ ∑ _d ∈ S.filter (r ∣ ·), R / r.totient :=
          sum_le_sum fun d hd ↦ div_le_div_of_nonneg_right (hS d (mem_filter.mp hd).1).2
            (by positivity)
        _ ≤ (R/r) * (R/r.totient) := by
          rw [sum_const,nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (card_divisibles hR hS hr0) (by positivity)
        _ = _ := by simp only [div_eq_mul_inv,mul_inv_rev]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (sum_reciprocal hD) (sq_nonneg _)

end Ptwo.Bil
