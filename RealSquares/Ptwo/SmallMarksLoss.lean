import Ptwo.SmallMarksProducts

/-!
# Truncation and the local-row penalty

Both losses are paid by the same exponential moment. The finite sum
of admissible local weights is bounded below without an asymptotic
formula for a squarefree counting function.
-/

noncomputable section
open Finset Real
namespace Ptwo.SmallMarks

variable {A : Finset ℕ} {d p : ℕ} {R t x a : ℝ}

def truncate (A : Finset ℕ) (R : ℝ) := A.filter fun d : ℕ => (d:ℝ) ≤ R

theorem texp_le (hp : 3 ≤ p) : texp (T p) ≤ 3 := by
  have h₃ : 1 ≤ T 3 := by
    apply le_of_mul_le_mul_left _ eg_pos
    rw [CellMass.T_three,mul_one]
    linarith only [eg_bounds.2]
  have ht := h₃.trans (T_mono (by exact_mod_cast hp : (3:ℝ) ≤ p))
  have h₁ := CellMass.lam_pos
  have h₂ := T_pos p
  rw [texp,div_le_iff₀ (by positivity)]
  linarith only [one_le_mul_of_one_le_of_one_le CellMass.lam_ge_one ht]

private theorem loss_step {v : ℝ} (hv : v ≤ 0) (ht : t ≤ 3) :
    1 ≤ 1/(1+0.546*exp (3*v)) + exp (t*v) := by
  have he := exp_pos (3*v)
  have he' : 0.546*exp (3*v) ≤ exp (t*v) :=
    (mul_le_of_le_one_left he.le (by norm_num : (0.546:ℝ) ≤ 1)).trans
      (exp_le_exp.mpr (mul_le_mul_of_nonpos_right ht hv))
  refine le_trans ?_ (add_le_add le_rfl he')
  field_simp
  nlinarith only [sq_nonneg (exp (3*v))]

private theorem weight_step (hR : 0 < R) (hd : 0 < d) (ht : 0 ≤ t) (ht' : t ≤ 3) :
    exp (0*log d)/d.totient ≤
      (if (d:ℝ) ≤ R then weights R d else 0) +
        exp (-(t*log R)) * (exp (t*log d)/d.totient) := by
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  have htot : 0 < (d.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hd
  rw [zero_mul,exp_zero,← mul_div_assoc,← exp_add,
    show -(t*log R)+t*log d = t*(log d-log R) by ring]
  split
  · rename_i hdr
    have he : exp (3*(log d-log R)) = ((d:ℝ)/R)^3 := by
      rw [show (3:ℝ) = ↑(3:ℕ) by norm_num, exp_nat_mul, exp_sub, exp_log hd', exp_log hR]
    have hs := loss_step (sub_nonpos.mpr (log_le_log hd' hdr)) ht'
    rw [he] at hs
    refine (div_le_div_of_nonneg_right hs htot.le).trans_eq ?_
    rw [add_div, weights, div_eq_mul_inv, one_div, one_div, mul_inv_rev]
  · rename_i hdr
    rw [zero_add]
    apply div_le_div_of_nonneg_right _ htot.le
    exact one_le_exp (mul_nonneg ht (sub_nonneg.mpr (log_le_log hR (le_of_not_ge hdr))))

theorem mass_loss (h : Products p A) (hp : 3 ≤ p) (hR : 0 < R) :
    eg*T p ≤ Gram.G (truncate A R) (weights R) +
      exp (-(texp (T p)*log R)) * moment A (texp (T p)) := by
  rw [← h.mass, Gram.G, truncate, sum_filter, moment, moment, mul_sum, ← sum_add_distrib]
  exact sum_le_sum fun d hd => weight_step hR
    (Nat.pos_of_ne_zero (h.sf d hd).ne_zero) (texp_pos (T_pos _)).le (texp_le hp)

theorem truncated_mass (h : Products p A) (hp : 3 ≤ p) (hR : 0 < R)
    (hscale : a*L x / T p ≤ texp (T p)*(log R-log 2)) :
    eg*T p * (1-eps x a (T p)) ≤ Gram.G (truncate A R) (weights R) := by
  have ht := T_pos p
  have hg := eg_pos
  have he : exp (-(texp (T p)*log R)) * moment A (texp (T p)) ≤ eg*T p*eps x a (T p) := by
    refine (mul_le_mul_of_nonneg_left (moment_at h) (exp_nonneg _)).trans ?_
    rw [mul_left_comm,← exp_add]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith only [hscale]))
      (mul_nonneg hg.le ht.le)
  linarith only [mass_loss h hp hR, he]

end Ptwo.SmallMarks
