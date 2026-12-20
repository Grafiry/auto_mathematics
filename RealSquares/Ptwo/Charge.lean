import Ptwo.ChargeCount

/-!
# Quantitative result from a verified panel margin

For L ≥ 14, the elementary bounds H ≥ 100 and L ≤ H already suffice
to absorb the cubic mass loss. No decimal approximation to exp(14)
or monotonicity calculation for L exp(−3L) is needed.
-/

noncomputable section
namespace Ptwo.Charge

variable {x ell Z : ℝ} {P : Plan}

theorem large_H (hx : 1 ≤ x) (hl : 14 ≤ L x) : 100 ≤ H x := by
  have he : 2 ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp 1]
  have h : (2:ℝ)^7 ≤ x+1 := by
    calc
      _ ≤ Real.exp 1 ^ 7 := pow_le_pow_left₀ (by norm_num) he 7
      _ = Real.exp (↑(7:ℕ)*1) := (Real.exp_nat_mul 1 7).symm
      _ ≤ Real.exp (L x) := Real.exp_le_exp.mpr (by norm_num; linarith)
      _ = _ := Real.exp_log (by linarith : 0 < x+1)
  unfold H
  linarith

theorem log_le_H (hx : 1 ≤ x) : L x ≤ H x := by
  unfold L H
  linarith only [Real.log_le_sub_one_of_pos (by linarith : 0 < x+1)]

theorem panel_loss (hx : 1 ≤ x) (hl : 14 ≤ L x) (heh : ell ≤ L x + 3/8) :
    ell * (1/(210*L x) + 0.2/(H x)^3) ≤ 0.005 := by
  have hL : 0 < L x := by linarith
  have hH := H_pos hx
  have hH' := large_H hx hl
  have h₁ : ell * (1/(210*L x)) ≤ 1.03/210 := by
    rw [← mul_div_assoc, mul_one, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [heh,hl]
  have h₂ : ell * (0.2/(H x)^3) ≤ 1.03*0.2/(100:ℝ)^2 := by
    calc
      _ ≤ 1.03*H x * (0.2/(H x)^3) :=
        mul_le_mul_of_nonneg_right (by linarith only [heh,hl,log_le_H hx]) (by positivity)
      _ = 1.03*0.2/(H x)^2 := by field_simp
      _ ≤ _ := div_le_div_of_nonneg_left (by norm_num) (by norm_num)
        (pow_le_pow_left₀ (by norm_num) hH' 2)
  rw [mul_add]
  exact (add_le_add h₁ h₂).trans (by norm_num)

theorem quantitative_of_total (hmass : MassBound) {x ell Z : ℝ} {P : Plan}
    (hx : 1 ≤ x) (hl : 14 ≤ L x) (hle : L x ≤ ell) (heh : ell ≤ L x + 3/8)
    (hv : Valid ell Z P) (hcost : 0.005 < ell - total x ell Z P) :
    H x / (210 * L x) < ((hits x).card:ℝ) := by
  have hell : 0 < ell := by linarith
  have hH := H_pos hx
  have hL : 0 < L x := by linarith
  have ht := (panel_loss hx hl heh).trans_lt (hcost.trans (count_margin hmass hx hell hle hv))
  have ht' := lt_of_mul_lt_mul_left ht hell.le
  have h : 1/(210*L x) < ((hits x).card:ℝ) / H x := lt_of_add_lt_add_right ht'
  rw [lt_div_iff₀ hH] at h
  rwa [one_div, inv_mul_eq_div] at h

end Ptwo.Charge
