import Ptwo.SmallMarksTotal

/-!
# Explicit small-prime strategies

Two uniform thresholds are provided. The wider version starts at
L = 21.75, conditional on T(Z) ≤ 0.05 L. The second uses the sharper
small-prime ratio of the original infinite-range argument.
-/

noncomputable section
open Finset Real
namespace Ptwo.SmallMarks

variable {x Z a : ℝ}

theorem endpoint (ha : 0 < a) (n : ℕ) (h : (6.4+n)*T Z ≤ a*L x) :
    2/(a*eg)*eps x a (T Z) ≤ 2/(a*1.781) * (1/2.71^n) := by
  have hg : 1.781 ≤ eg := by linarith only [eg_bounds.1]
  have he : eps x a (T Z) ≤ exp (-(n:ℝ)) := by
    unfold eps
    rw [exp_le_exp, sub_le_comm, le_div_iff₀ (T_pos _)]
    linarith only [h]
  have h₁ : 2.71^n ≤ exp (n:ℝ) := by
    have hl := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.71)
      (by linarith only [exp_one_gt_d9] : 2.71 ≤ exp 1) n
    rwa [← exp_nat_mul, mul_one] at hl
  have h₂ : exp (-(n:ℝ)) ≤ 1/2.71^n := by
    rw [exp_neg,← one_div]
    exact one_div_le_one_div_of_le (by positivity) h₁
  exact mul_le_mul (div_le_div_of_nonneg_left (by norm_num) (by positivity)
    (mul_le_mul_of_nonneg_left hg ha.le)) (he.trans h₂) (eps_pos _ _ _).le (by positivity)

theorem wide (hlocal : LocalBound) (hr : Rosser23) (ha : AxlerProduct)
    (hx : 1 ≤ x) (hl : 21.75 ≤ L x) (hz : 3 ≤ Z) (ht : T Z ≤ 0.05*L x) :
    ∃ S y, Strategy x Z S y ∧
      (∑ p ∈ below Z, cost x p (S p) (y p)) ≤ L x * (1-V Z) + 0.00003 := by
  obtain ⟨S,y,hS,hC⟩ := generic hlocal (CellMass.shift_ok hr ha) (budget_wide hx hl hz ht)
  refine ⟨S,y,hS,hC.trans ?_⟩
  rw [add_assoc]
  refine add_le_add le_rfl ?_
  have h := endpoint (x:=x) (Z:=Z) (by norm_num : (0:ℝ) < 0.88) 11
    (by push_cast; linarith only [ht,T_pos Z])
  exact (add_le_add h le_rfl).trans (by norm_num)

theorem large (hlocal : LocalBound) (hr : Rosser23) (ha : AxlerProduct)
    (hx : 1 ≤ x) (hl : 600 ≤ L x) (hz : 3 ≤ Z) (ht : T Z ≤ 0.0300004*L x) :
    ∃ S y, Strategy x Z S y ∧
      (∑ p ∈ below Z, cost x p (S p) (y p)) ≤ L x * (1-V Z) + 0.00000001 := by
  obtain ⟨S,y,hS,hC⟩ := generic hlocal (CellMass.shift_ok hr ha) (budget_large hx hl hz ht)
  refine ⟨S,y,hS,hC.trans ?_⟩
  rw [add_assoc]
  refine add_le_add le_rfl ?_
  have h := endpoint (x:=x) (Z:=Z) (by norm_num : (0:ℝ) < 0.96) 25
    (by push_cast; linarith only [ht,T_pos Z])
  exact (add_le_add h le_rfl).trans (by norm_num)

end Ptwo.SmallMarks
