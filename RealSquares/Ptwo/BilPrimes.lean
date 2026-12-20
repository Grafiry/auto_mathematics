import Ptwo.BilDefs
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Prime count on a closed dyadic interval. The elementary central
binomial coefficient argument also handles an integral left endpoint. -/
noncomputable section
open Finset Real
open scoped BigOperators
namespace Ptwo.Bil

lemma log_half {P : ℝ} (hp : 0 < P) : Real.log P ≤ P/2 := by
  have h := Real.log_le_sub_one_of_pos (show 0 < P/2 by positivity)
  rw [Real.log_div hp.ne' (by norm_num)] at h
  linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]

lemma prime_count {P : ℝ} (hp : 0 < P) (hu : 100 ≤ Real.log P) {A : Finset ℕ}
    (hA : ∀ p ∈ A, p.Prime ∧ P ≤ (p:ℝ) ∧ (p:ℝ) ≤ 2*P) :
    (A.card:ℝ) ≤ 3*P/Real.log P := by
  let n := ⌈P⌉₊
  let B := A.erase n
  let c := (n+n).choose n
  have hcard : (A.card:ℝ) ≤ B.card + (1:ℝ) := by
    by_cases hn : n ∈ A
    · exact_mod_cast (card_erase_add_one hn).symm.le
    · simp [B,erase_eq_of_notMem hn]
  have hc : 0 < c := Nat.choose_pos (Nat.le_add_right _ _)
  have hsub : B ⊆ c.primeFactors := by
    intro p hp'
    obtain ⟨hne,hpa⟩ := mem_erase.mp hp'
    obtain ⟨hpr,hl,hh⟩ := hA p hpa
    have hlt : n < p := lt_of_le_of_ne (Nat.ceil_le.mpr hl) (Ne.symm hne)
    have hhi : p ≤ n+n := by
      have h : (p:ℝ) ≤ (n:ℝ)+n := by linarith [show P ≤ (n:ℝ) from Nat.le_ceil P]
      exact_mod_cast h
    exact hpr.mem_primeFactors (hpr.dvd_choose_add hlt hlt hhi) hc.ne'
  have hprod : (∏ p ∈ B, p) ≤ 2^(n+n) :=
    (Nat.le_of_dvd hc ((prod_dvd_prod_of_subset _ _ _ hsub).trans
      (Nat.prod_primeFactors_dvd c))).trans (Nat.choose_le_two_pow _ _)
  have hn' : (n:ℝ) < P+1 := Nat.ceil_lt_add_one hp.le
  have hlog : (B.card:ℝ)*Real.log P ≤ 2*(n:ℝ) := by
    have hp' : ∀ p ∈ B, 0 < (p:ℝ) := fun p h ↦ hp.trans_le (hA p (mem_erase.mp h).2).2.1
    calc
      _ = ∑ _p ∈ B, Real.log P := by rw [sum_const,nsmul_eq_mul]
      _ ≤ ∑ p ∈ B, Real.log p := sum_le_sum fun p h ↦
        Real.log_le_log hp (hA p (mem_erase.mp h).2).2.1
      _ = Real.log (∏ p ∈ B, (p:ℝ)) := (Real.log_prod (fun p h ↦ (hp' p h).ne')).symm
      _ ≤ Real.log ((2:ℝ)^(n+n)) := Real.log_le_log (prod_pos hp') (by rw [← Nat.cast_prod]; exact_mod_cast hprod)
      _ ≤ _ := by
        rw [Real.log_pow,Nat.cast_add]
        have h2 := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)
        nlinarith [Nat.cast_nonneg (α:=ℝ) n]
  rw [le_div_iff₀ (by linarith : 0 < Real.log P)]
  linarith [mul_le_mul_of_nonneg_right hcard (show 0 ≤ Real.log P by linarith),log_half hp]

end Ptwo.Bil
