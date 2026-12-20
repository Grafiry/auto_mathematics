import Ptwo.GramBasic

/-! Weak duality as a pointwise completion of squares. -/

noncomputable section
open Finset
namespace Ptwo.Gram

variable {S Q : Finset ℕ} {g y a : ℕ → ℝ} {A : ℝ}

theorem primal_square (h : Data S Q g) (A : ℝ) (a : ℕ → ℝ) :
    ∑ d ∈ S, g d * (A / G S g + vector S Q g a d)^2 =
      A^2 / G S g + quad S Q g a := by
  calc
    _ = G S g * (A / G S g)^2 + (2 * (A/G S g)) *
        (∑ d ∈ S, g d * vector S Q g a d) + quad S Q g a := by
      change _ = (∑ d ∈ S, g d) * _ + _ + _
      rw [quad, pairing, sum_mul, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun d _ => by ring
    _ = _ := by
      rw [vector_centered h, mul_zero, add_zero]
      have := G_pos h
      field_simp

theorem primal_obj (h : Data S Q g) (A : ℝ) (a : ℕ → ℝ) :
    obj S g (primal S Q g A a) = A^2/G S g + quad S Q g a := by
  rw [← primal_square h]
  refine sum_congr rfl fun d hd => ?_
  have := h.pos d hd
  unfold primal
  field_simp

private theorem complete {r : ℝ} (hr : 0 < r) (u v : ℝ) :
    2*u*v - r*v^2 ≤ u^2/r := by
  rw [le_div_iff₀ hr]
  nlinarith only [sq_nonneg (u-r*v)]

theorem weak (h : Data S Q g) (hf : Feasible S Q A y) (ha : Positive Q a) :
    A^2/G S g + functional S Q g A a ≤ obj S g y := by
  have he : 2 * (A^2 / G S g) + 2 * (∑ d ∈ S, y d * vector S Q g a d) -
      (A^2/G S g + quad S Q g a) ≤ obj S g y := by
    rw [← primal_square h, show A^2 / G S g =
        (∑ d ∈ S, y d) * (A/G S g) by rw [← base, hf.1, sq, mul_div_assoc]]
    rw [sum_mul, mul_sum, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    refine sum_le_sum fun d hd => ?_
    apply le_trans _ (complete (h.pos d hd) (y d) (A/G S g + vector S Q g a d))
    exact le_of_eq (by ring)
  unfold functional
  linarith only [he,linear_le hf ha g]

end Ptwo.Gram
