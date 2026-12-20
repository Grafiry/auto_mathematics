import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.Complex.ExponentialBounds

/-! A lower bound at the left endpoint of the square-prime tail.
The threshold 22 is covered by seven finite primorial inequalities and
an analytic comparison of psi and theta. -/
noncomputable section
open Real Chebyshev Finset
open scoped BigOperators
namespace Ptwo.Repeat

lemma log4_le : Real.log 4 ≤ 1.3863 := by
  rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow, Nat.cast_ofNat]
  linarith [Real.log_two_lt_d9]

private lemma high_log {x : ℝ} (hx : 729 ≤ x) :
    Real.log x ≤ Real.sqrt x / 4 ∧ Real.log (x+1) ≤ 0.011*x := by
  have hx0 : 0 < x := by linarith
  have hs : 27 ≤ Real.sqrt x := Real.le_sqrt_of_sq_le (by linarith)
  have he : Real.log 32 = 5*Real.log 2 := by
    rw [show (32:ℝ) = 2^5 by norm_num, Real.log_pow]
    norm_num
  have h := Real.log_le_sub_one_of_pos (show 0 < Real.sqrt x/32 by positivity)
  rw [Real.log_div (by positivity) (by norm_num),Real.log_sqrt hx0.le,he] at h
  have hl : Real.log x ≤ Real.sqrt x/4 := by linarith [Real.log_two_lt_d9]
  have hl' : Real.log (x+1) ≤ Real.log 2 + Real.log x := by
    rw [← Real.log_mul (by norm_num) hx0.ne']
    exact Real.log_le_log (by positivity) (by linarith)
  have hxs : 27 * Real.sqrt x ≤ x := by nlinarith [Real.sq_sqrt hx0.le]
  exact ⟨hl,by linarith [Real.log_two_lt_d9]⟩

private lemma roots {x : ℝ} (hx : 729 ≤ x) :
    Real.sqrt x ≤ x / 27 ∧ x^((1:ℝ)/3) ≤ x / 81 ∧
      x^((1:ℝ)/4) ≤ Real.sqrt x / 5 := by
  have hx0 : 0 < x := by linarith
  have hs : 27 ≤ Real.sqrt x := Real.le_sqrt_of_sq_le (by linarith)
  have hc : (x^((1:ℝ)/3))^3 = x := by
    rw [← Real.rpow_mul_natCast hx0.le]
    norm_num
  have hc' : 9 ≤ x^((1:ℝ)/3) := by
    apply (pow_le_pow_iff_left₀ (by norm_num) (by positivity) (by norm_num : 3 ≠ 0)).mp
    rw [hc]
    linarith
  have hf : (x^((1:ℝ)/4))^2 = Real.sqrt x := by
    rw [← Real.rpow_mul_natCast hx0.le,Real.sqrt_eq_rpow]
    norm_num
  have hf' : 5 ≤ x^((1:ℝ)/4) := by
    apply (sq_le_sq₀ (by norm_num) (by positivity)).mp
    rw [hf]
    linarith
  refine ⟨by nlinarith [Real.sq_sqrt hx0.le],?_,by nlinarith⟩
  have h := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hc' 2)
    (by positivity : 0 ≤ x^((1:ℝ)/3))
  linarith

private lemma power_sum {x : ℝ} (hx : 729 ≤ x) :
    Chebyshev.psi x - Chebyshev.theta x ≤
      Real.log 4 * Real.sqrt x + Real.log 4 * x^((1:ℝ)/3) +
        2 * Real.log x * x^((1:ℝ)/4) := by
  let N := ⌊Real.log x / Real.log 2⌋₊
  let I := Icc 2 N
  have hx0 : 0 < x := by linarith
  have hl4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have hi : (I.card:ℝ) ≤ Real.log x/Real.log 2 := by
    refine le_trans ?_ (Nat.floor_le (div_nonneg hl hl2.le))
    apply Nat.cast_le.mpr
    rw [show I = Icc 2 N from rfl,Nat.card_Icc]
    change N + 1 - 2 ≤ N
    omega
  let a := Real.log 4 * Real.sqrt x
  let b := Real.log 4 * x^((1:ℝ)/3)
  let c := Real.log 4 * x^((1:ℝ)/4)
  have ha : 0 ≤ a := by unfold a; positivity
  have hb : 0 ≤ b := by unfold b; positivity
  have hc : 0 ≤ c := by unfold c; positivity
  have hbound : ∀ i ∈ I, Chebyshev.theta (x^((1:ℝ)/i)) ≤
        (if i = 2 then a else 0) + (if i = 3 then b else 0) + c := by
    intro i hi
    refine (theta_le_log4_mul_x (by positivity : 0 ≤ x^((1:ℝ)/i))).trans ?_
    by_cases h2 : i = 2
    · subst i
      simp only [Nat.cast_ofNat,↓reduceIte,show (2:ℕ) ≠ 3 by decide,add_zero]
      rw [← Real.sqrt_eq_rpow]
      exact le_add_of_nonneg_right hc
    by_cases h3 : i = 3
    · subst i
      simp only [Nat.cast_ofNat,↓reduceIte,show (3:ℕ) ≠ 2 by decide,zero_add]
      exact le_add_of_nonneg_right hc
    have h4 : 4 ≤ (i:ℝ) := by
      have h := (mem_Icc.mp hi).1
      exact_mod_cast (show 4 ≤ i by omega)
    simp only [h2,h3,↓reduceIte,zero_add]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by linarith)
      (one_div_le_one_div_of_le (by norm_num) h4)) hl4
  rw [psi_eq_theta_add_sum_theta (by linarith : 2 ≤ x),add_sub_cancel_left]
  refine (sum_le_sum hbound).trans ?_
  rw [sum_add_distrib,sum_add_distrib,sum_ite_eq',sum_ite_eq',sum_const,nsmul_eq_mul]
  apply add_le_add
  · exact add_le_add (by split <;> [exact le_rfl;exact ha])
      (by split <;> [exact le_rfl;exact hb])
  · refine (mul_le_mul_of_nonneg_right hi hc).trans_eq ?_
    unfold c
    rw [show (4:ℝ) = 2^2 by norm_num,Real.log_pow,Nat.cast_ofNat]
    field_simp

lemma theta_large {n : ℕ} (hn : 729 ≤ n) :
    (n:ℝ)/2 ≤ Chebyshev.theta n := by
  have hn' : (729:ℝ) ≤ n := by exact_mod_cast hn
  have h₀ : 0 ≤ (n:ℝ) := Nat.cast_nonneg _
  obtain ⟨hl,hl'⟩ := high_log hn'
  obtain ⟨hs,hc,hf⟩ := roots hn'
  have hsq : 2 * Real.log n * (n:ℝ)^((1:ℝ)/4) ≤ 0.1*n := by
    calc
      _ ≤ 2*(Real.sqrt n/4)*(Real.sqrt n/5) := by gcongr
      _ = _ := by nlinarith [Real.sq_sqrt h₀]
  have hsa := mul_le_mul log4_le hs (Real.sqrt_nonneg _) (by norm_num)
  have hca := mul_le_mul log4_le hc (by positivity) (by norm_num)
  linarith only [hsa,hca,hsq,hl',psi_ge n,power_sum hn',
    mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le h₀,hn']

private lemma primorial_interval {a b n m : ℕ} (ha : a ≤ n) (hb : n ≤ b)
    (h : 2^m ≤ primorial a) (hm : 50*b ≤ 69*m) :
    (n:ℝ)/2 ≤ Chebyshev.theta n := by
  have h₀ : (2:ℝ)^m ≤ (primorial a:ℝ) := by exact_mod_cast h
  have h₁ := Real.log_le_log (by positivity) h₀
  rw [Real.log_pow] at h₁
  have h₂ : 50*(n:ℝ) ≤ 69*m := by exact_mod_cast (Nat.mul_le_mul_left 50 hb).trans hm
  refine le_trans ?_ (theta_mono (Nat.cast_le.mpr ha))
  rw [theta_eq_log_primorial,Nat.floor_natCast]
  linarith [mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (Nat.cast_nonneg (α:=ℝ) m)]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 5000 in
theorem theta_lower {n : ℕ} (hn : 22 ≤ n) :
    (n:ℝ)/2 ≤ Chebyshev.theta n := by
  by_cases h : 729 ≤ n
  · exact theta_large h
  by_cases h₁ : n ≤ 31
  · exact primorial_interval (m:=23) hn h₁ (by decide +kernel) (by decide)
  by_cases h₂ : n ≤ 51
  · exact primorial_interval (a:=32) (m:=37) (by omega) h₂ (by decide +kernel) (by decide)
  by_cases h₃ : n ≤ 81
  · exact primorial_interval (a:=52) (m:=59) (by omega) h₃ (by decide +kernel) (by decide)
  by_cases h₄ : n ≤ 139
  · exact primorial_interval (a:=82) (m:=101) (by omega) h₄ (by decide +kernel) (by decide)
  by_cases h₅ : n ≤ 251
  · exact primorial_interval (a:=140) (m:=182) (by omega) h₅ (by decide +kernel) (by decide)
  by_cases h₆ : n ≤ 460
  · exact primorial_interval (a:=252) (m:=334) (by omega) h₆ (by decide +kernel) (by decide)
  exact primorial_interval (a:=461) (b:=728) (m:=631) (by omega) (by omega)
    (by decide +kernel) (by decide)

end Ptwo.Repeat
