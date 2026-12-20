import Ptwo.BilVDC
import Ptwo.BilEnvelope

/-! Summation by parts for a single off-diagonal pair, with explicit
constants and arbitrary integral endpoints in the dyadic interval. -/
noncomputable section
open Finset Real
open scoped BigOperators ComplexConjugate
namespace Ptwo.Bil
open Trig

theorem abel_identity {a b : ℕ} (hab : a ≤ b) (w : ℕ → ℝ) (z : ℕ → ℂ) :
    (∑ n ∈ Icc a b, (w n:ℂ)*z n) =
      (w b:ℂ) * (∑ n ∈ Icc a b, z n) +
        ∑ n ∈ Ico a b, ((w n-w (n+1):ℝ):ℂ) * ∑ j ∈ Icc a n, z j := by
  induction b,hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    rw [sum_Icc_succ_top (by omega),ih,sum_Icc_succ_top (by omega),sum_Ico_succ_top hab,
      Complex.ofReal_sub]
    ring

theorem abel_bound {P t u A : ℝ} (hp : 1 ≤ P) (ht : 0 < t) (hu : 0 < u) (hA : A ≠ 0)
    {a b : ℕ} (ha : P ≤ (a:ℝ)) (hb : (b:ℝ) ≤ 2*P) :
    ‖∑ n ∈ Icc a b, ((amp P t n * amp P u n : ℝ):ℂ) * wave (A/n)‖ ≤
      238*(V t*V u)*(Real.sqrt (|A|/P)+P/Real.sqrt (|A|/P)) := by
  have hp0 := zero_lt_one.trans_le hp
  have hV := mul_nonneg (V_nonneg t) (V_nonneg u)
  let B := 14*(Real.sqrt (|A|/P)+P/Real.sqrt (|A|/P))
  have hB : 0 ≤ B := by unfold B; positivity
  by_cases hab : a ≤ b
  · let w n := amp P t n * amp P u n
    have hbell : Located P b := located_interval ha hb (mem_Icc.mpr ⟨hab,le_rfl⟩)
    have h₁ : ‖(w b:ℂ) * (∑ n ∈ Icc a b, wave (A/n))‖ ≤ V t * V u * B := by
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
      exact mul_le_mul (product_bound hp ht hu hbell) (reciprocal_sum hp ha hb hA)
        (norm_nonneg _) hV
    have h₂ : ‖∑ n ∈ Ico a b, ((w n-w (n+1):ℝ):ℂ) *
        ∑ j ∈ Icc a n, wave (A/j)‖ ≤ 16*(V t*V u)*B := by
      calc
        _ ≤ ∑ _n ∈ Ico a b, 16*(V t*V u)/P * B := by
          apply norm_sum_le_of_le
          intro n hn
          have h₀ := mem_Ico.mp hn
          have hn' := located_interval ha hb (mem_Icc.mpr ⟨h₀.1,h₀.2.le⟩)
          have hm' := located_interval ha hb (mem_Icc.mpr (show a ≤ n+1 ∧ n+1 ≤ b by omega))
          rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_sub_comm]
          exact mul_le_mul (product_diff hp ht hu hn' hm') (reciprocal_sum hp ha hn'.hi hA)
            (norm_nonneg _) (by positivity)
        _ ≤ P*(16*(V t*V u)/P * B) := by
          rw [sum_const,nsmul_eq_mul,Nat.card_Ico,Nat.cast_sub hab]
          exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = _ := by field_simp
    rw [abel_identity hab w (fun n ↦ wave (A/n))]
    exact (norm_add_le _ _).trans ((add_le_add h₁ h₂).trans_eq (by unfold B; ring))
  · rw [Icc_eq_empty_of_lt (lt_of_not_ge hab),sum_empty,norm_zero]
    positivity

end Ptwo.Bil
