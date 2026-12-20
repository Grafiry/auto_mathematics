import Ptwo.Gamma
import Mathlib.Analysis.Complex.ExponentialBounds

noncomputable section
open Real
namespace Ptwo
def eg : ℝ := Real.exp Real.eulerMascheroniConstant
theorem eg_pos : 0 < eg := Real.exp_pos _

namespace Gamma
lemma bounds : 0.57721566 < eulerMascheroniConstant ∧
    eulerMascheroniConstant < 0.57721568 := by
  obtain ⟨h₁,h₂⟩ := sandwich (show 1 ≤ 32 by decide)
  have hh : (harmonic 32 : ℝ) = 586061125622639/144403552893600 := by norm_num
  have hl : Real.log 32 = 5*Real.log 2 := by
    rw [show (32:ℝ) = 2^5 by norm_num, Real.log_pow]
    norm_num
  unfold seq corr at h₁ h₂
  rw [hh, Nat.cast_ofNat,hl] at h₁ h₂
  constructor
  · linarith only [h₁,Real.log_two_lt_d9]
  · linarith only [h₂,Real.log_two_gt_d9]

lemma exp_lower : (1.7810724:ℝ) < Real.exp 0.57721566 := by
  have h := (abs_le.mp (Real.exp_bound (by norm_num : |(0.57721566:ℝ)| ≤ 1)
    (show 0 < 12 by decide))).1
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith only [h]
lemma exp_upper : Real.exp 0.57721568 < 1.78107245 := by
  have h := Real.exp_bound' (by norm_num : (0:ℝ) ≤ 0.57721568) (by norm_num)
    (show 0 < 12 by decide)
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith only [h]
end Gamma

lemma eg_bounds : 1.7810724 < eg ∧ eg < 1.78107245 :=
  ⟨Gamma.exp_lower.trans (Real.exp_lt_exp.mpr Gamma.bounds.1),
   (Real.exp_lt_exp.mpr Gamma.bounds.2).trans Gamma.exp_upper⟩
lemma eg_inv_bounds : 0.56145947 < eg⁻¹ ∧ eg⁻¹ < 0.56145949 := by
  rw [← one_div, lt_div_iff₀ eg_pos, div_lt_iff₀ eg_pos]
  constructor <;> linarith only [eg_bounds.1,eg_bounds.2]
end Ptwo
