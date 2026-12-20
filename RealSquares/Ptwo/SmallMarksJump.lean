import Ptwo.SmallMarksDefs
import Ptwo.CellMassCapacity
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Deterministic exponential moment, one prime at a time

An occupied p contributes the factor exp(t log p) on that part of
the mass. Relative to the unweighted factor p/(p−1), the extra cost
is bounded by the exponential of 6.4 times the normalized cell width.
-/

noncomputable section
open Real Finset
namespace Ptwo.SmallMarks

variable {p : ℕ} {A : Finset ℕ} {U : ℝ}

theorem texp_pos (hU : 0 < U) : 0 < texp U :=
  div_pos (by norm_num) (mul_pos CellMass.lam_pos hU)

theorem moment_add (hp : p.Prime) (h : Products p A) (t : ℝ) :
    moment (CellMass.adjoin p A) t =
      moment A t * (1 + exp (t*log p)/((p:ℝ)-1)) := by
  have hs : CellMass.Fresh A p := by
    intro d hd hpd
    exact (lt_irrefl _) (h.earlier d hd p (Nat.mem_primeFactors.mpr ⟨hp,hpd,(h.sf d hd).ne_zero⟩))
  unfold moment
  rw [CellMass.sum_adjoin hp.pos hs, sum_mul, ← sum_add_distrib]
  refine sum_congr rfl fun d hd => ?_
  have hcop := hp.coprime_iff_not_dvd.mpr (hs d hd)
  have hd' := (h.sf d hd).ne_zero
  rw [Nat.totient_mul hcop, Nat.totient_prime hp, Nat.cast_mul, Nat.cast_mul,
    Nat.cast_sub hp.pos, Nat.cast_one, Real.log_mul
      (by exact_mod_cast hp.ne_zero) (by exact_mod_cast hd'), mul_add, Real.exp_add]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

private theorem exp_two : exp 2 ≤ 7.4 := by
  rw [show (2:ℝ) = 1+1 by norm_num, Real.exp_add, ← sq]
  exact (pow_le_pow_left₀ (exp_pos _).le exp_one_lt_d9.le 2).trans (by norm_num)

private theorem chord {v : ℝ} (hv : 0 ≤ v) (hv' : v ≤ 1) :
    exp (2*v) - 1 ≤ 6.4*v := by
  have h := convexOn_exp.2 (x:=2) (y:=0) (Set.mem_univ _) (Set.mem_univ _) hv
    (sub_nonneg.mpr hv') (by ring)
  rw [smul_eq_mul, smul_eq_mul, mul_zero, add_zero, Real.exp_zero,
    smul_eq_mul, smul_eq_mul, mul_one, mul_comm v 2] at h
  linarith only [h, mul_le_mul_of_nonneg_left exp_two hv]

theorem jump_le (hp : p.Prime) (hshift : Real.log p ≤ lam*T p) (hu : T p ≤ U) :
    1 + exp (texp U * log p) / ((p:ℝ)-1) ≤
      factor p * exp (6.4 * (right p-T p)/U) := by
  have ht := T_pos p
  have hl := CellMass.lam_pos
  have hu' := ht.trans_le hu
  have hp' := prime_gt hp
  have hd := sub_pos.mpr hp'
  have hpp := zero_lt_one.trans hp'
  have h₁ : texp U * log p ≤ 2*(T p / U) := by
    unfold texp
    field_simp
    linarith only [hshift]
  have h₂ : exp (texp U * log p) - 1 ≤ 6.4*(T p / U) :=
    (sub_le_sub_right (exp_le_exp.mpr h₁) 1).trans
      (chord (div_nonneg ht.le hu'.le) ((div_le_one hu').mpr hu))
  have h₃ : (exp (texp U * log p)-1) / p ≤ 6.4*(right p-T p)/U := by
    refine (div_le_div_of_nonneg_right h₂ hpp.le).trans ?_
    rw [right_diff hp]
    field_simp
    linarith only [ht]
  have he : 1 + (exp (texp U * log p)-1)/p ≤ exp (6.4*(right p-T p)/U) := by
    rw [add_comm]
    exact (add_le_add_left h₃ 1).trans (add_one_le_exp _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he (zero_le_one.trans (factor_gt hp).le))
  rw [factor]
  field_simp
  linarith

end Ptwo.SmallMarks
