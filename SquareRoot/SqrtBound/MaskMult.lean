import SqrtBound.MaskDefs

/-! Pointwise multiplicity bound for an individual difference. -/

noncomputable section
open Finset
namespace RootSieve

theorem mult_le_nat (H r s k : ℕ) (hr : 1 ≤ r) (hs : Nat.Coprime r s) :
    mult H r s k ≤ H/r + 1 := by
  unfold mult
  conv_rhs => rw [← card_range (H/r + 1)]
  apply card_le_card_of_injOn (fun u => u.1/r)
  · intro u hu
    have h : u.1 ≤ H := (mem_Icc.mp (mem_product.mp (mem_filter.mp hu).1).1).2
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right h))
  · intro u hu v hv h
    have e₁ := (mem_filter.mp hu).2
    have e₂ := (mem_filter.mp hv).2
    have he : u.1 * s ≡ v.1 * s [MOD r] := by rw [e₁, e₂]; simp
    have he' : u.1 % r = v.1 % r := he.cancel_right_of_coprime hs
    have h₁ : u.1 = v.1 := by
      rw [← Nat.mod_add_div u.1 r, he', show u.1 / r = v.1 / r from h, Nat.mod_add_div]
    rw [h₁] at e₁
    exact Prod.ext h₁ (Nat.eq_of_mul_eq_mul_right hr (Nat.add_right_cancel (e₁.symm.trans e₂)))

theorem mult_le (H r s k : ℕ) (hr : 1 ≤ r) (hs : Nat.Coprime r s) :
    (mult H r s k : ℝ) ≤ 1 + (H : ℝ)/r := by
  have h : ((H/r : ℕ) : ℝ) ≤ (H:ℝ)/r := by
    rw [le_div_iff₀ (by positivity), mul_comm]
    exact_mod_cast Nat.mul_div_le H r
  rw [add_comm]
  exact (show (mult H r s k : ℝ) ≤ ((H/r : ℕ):ℝ)+1 by
    exact_mod_cast mult_le_nat H r s k hr hs).trans (add_le_add_left h _)

end RootSieve
