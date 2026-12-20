import Ptwo.ChargePointwise
import Ptwo.ChargeTail

/-!
# From the pointwise majorant to the count

Every contribution is expanded on the same finite open band. The
indicator for Omega ≤ 2 costs at most one before normalization.
-/

noncomputable section
open Finset
namespace Ptwo.Charge

variable {x ell Z : ℝ} {P : Plan}

private theorem mark_sum (x : ℝ) (A : Finset ℕ) (a : ℕ → ℕ)
    (S : ℕ → Finset ℕ) (y : ℕ → ℕ → ℝ) :
    (∑ m ∈ band x, w x m *
      ∑ p ∈ A, if a p ∣ m then (U (S p) (y p) (m/a p))^2 else 0) / H x =
    ∑ p ∈ A, cost x (a p) (S p) (y p) := by
  simp only [mul_sum, mul_ite, mul_zero]
  rw [sum_comm, div_eq_mul_inv, sum_mul]
  exact sum_congr rfl fun p _ => by rw [← div_eq_mul_inv, cost, sum_filter]

theorem charge_cost (hx : 1 ≤ x) (hell : 0 ≤ ell) (hL : L x ≤ ell)
    (hv : Valid ell Z P) :
    (∑ m ∈ band x, w x m * charge ell Z P m) / H x ≤ total x ell Z P := by
  classical
  simp only [charge, mul_add, sum_add_distrib, add_div, total]
  unfold mark repeatMark
  rw [mark_sum x P.marks (fun p => p) P.S P.y,
    mark_sum x P.repeats (fun p => p^2) P.V P.z]
  exact add_le_add le_rfl (tail_le hx hL hell hv.zlo)

theorem count_raw (hx : 1 ≤ x) (hell : 0 ≤ ell) (hL : L x ≤ ell)
    (hv : Valid ell Z P) :
    ell * (∑ m ∈ band x, w x m) ≤ ell * ((hits x).card:ℝ) +
      ∑ m ∈ band x, w x m * charge ell Z P m := by
  rw [hits, card_filter, Nat.cast_sum, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun m hm => ?_
  by_cases h : Omega m ≤ 2
  · rw [ite_eq_left h, Nat.cast_one, mul_one]
    exact (mul_le_of_le_one_right hell (weight_le x m)).trans
      (le_add_of_nonneg_right (mul_nonneg (weight_nonneg x m) (charge_nonneg hell Z P m)))
  · rw [ite_eq_right h, Nat.cast_zero, mul_zero, zero_add, mul_comm]
    exact mul_le_mul_of_nonneg_left (pointwise hx hL hv hm (by omega)) (weight_nonneg x m)

theorem count_normalized (hx : 1 ≤ x) (hell : 0 ≤ ell) (hL : L x ≤ ell)
    (hv : Valid ell Z P) :
    ell * ((∑ m ∈ band x, w x m) / H x) ≤
      ell * (((hits x).card:ℝ) / H x) + total x ell Z P := by
  have h := div_le_div_of_nonneg_right (count_raw hx hell hL hv) (H_pos hx).le
  rw [add_div, mul_div_assoc, mul_div_assoc] at h
  exact h.trans (add_le_add le_rfl (charge_cost hx hell hL hv))

theorem count_margin (hmass : MassBound) (hx : 1 ≤ x) (hell : 0 < ell)
    (hL : L x ≤ ell) (hv : Valid ell Z P) :
    ell - total x ell Z P <
      ell * (((hits x).card:ℝ) / H x + 0.2/(H x)^3) := by
  have h₁ := mul_lt_mul_of_pos_left (hmass x hx) hell
  have h₂ := count_normalized hx hell.le hL hv
  linarith only [h₁,h₂]

end Ptwo.Charge
