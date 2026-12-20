import Ptwo.GammaNumeric
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Independent scalar check of the weaker 4/sqrt(D) constant from
Ramaré and Akhilesh, Theorem 1.3 with A₀ = 3/2, Lemmas 6.1 and 8.5.
See notes/ramare-check.md. This is not imported by the main proof. -/
noncomputable section
open Real
namespace RamareAudit

lemma geometric : 1.224 ≤ √(3/2:ℝ) ∧ √(3/2:ℝ) ≤ 1.225 := by
  constructor
  · exact Real.le_sqrt_of_sq_le (by norm_num)
  · exact Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩

lemma log_term :
    |log ((3:ℝ)/2) - (1 - eulerMascheroniConstant)| ≤ 0.018 := by
  rw [log_div (by norm_num) (by norm_num), abs_le]
  constructor <;> linarith only [Real.log_two_gt_d9, Real.log_two_lt_d9,
    Real.log_three_gt_d9, Real.log_three_lt_d9,Ptwo.Gamma.bounds.1,Ptwo.Gamma.bounds.2]

theorem relaxed :
    0.508*(2*√(3/2:ℝ) + 1 + √(3/2:ℝ) * |log ((3:ℝ)/2) - (1-eulerMascheroniConstant)|)
      + (6/11)*4.95/√(3/2:ℝ) < 4 := by
  calc
    _ ≤ 0.508*(2*1.225 + 1 + 1.225*0.018)+(6/11)*4.95/(1.224:ℝ) := by
      gcongr
      · exact geometric.2
      · exact geometric.2
      · exact log_term
      · exact geometric.1
    _ < _ := by norm_num

#print axioms relaxed
end RamareAudit
