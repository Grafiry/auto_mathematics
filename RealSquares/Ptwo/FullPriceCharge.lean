import Ptwo.FullPriceDrift

/-! Each scalar test pays its share of the degree-one constraint cost. -/

noncomputable section
open Real Ptwo.Fixed
namespace Ptwo.FullPrice

variable {R : Rect} {l r : ℕ}

theorem Bin.eta_lt (hbin : Bin R l r) : value (upperEta R l r) < 1 := by
  have h : upperEta R l r < S := by
    by_contra! he
    have hd := hbin.dpos
    rw [den,Nat.sub_eq_zero_of_le he,mulL,zero_mul,Nat.zero_div] at hd
    omega
  exact (value_lt.mpr h).trans_eq value_S

namespace Model
variable (s : Model) {q : ℕ} {x : ℝ}

def extra (q : ℕ) := Row.extra (Real.sqrt s.y) (1/s.sigma) s.U s.load q

theorem load_lt (hbin : Bin s.R l r) (hq : q ∈ s.Q) (hx : x ∈ s.cell q)
    (hl : value l ≤ x) (hr : x ≤ value r) : s.load q < 1 :=
  (s.load_bound hbin hq hx hl hr).trans_lt hbin.eta_lt

theorem den_bound (hbin : Bin s.R l r) (hq : q ∈ s.Q) (hx : x ∈ s.cell q)
    (hl : value l ≤ x) (hr : x ≤ value r) :
    value (den s.R l r) ≤ (1-s.load q)*x := by
  have h₁ := hbin.eta_lt
  have h₂ := s.load_bound hbin hq hx hl hr
  rw [den]
  refine (mulL_le _ _).trans (mul_le_mul ?_ hl (nonneg _)
    (sub_nonneg.mpr (h₂.trans h₁.le)))
  rw [value_sub_max,value_S,max_eq_left (sub_nonneg.mpr h₁.le)]
  exact sub_le_sub_left h₂ _

theorem numerator_bound (hbin : Bin s.R l r) (hq : q ∈ s.Q) (hx : x ∈ s.cell q)
    (hl : value l ≤ x) (hr : x ≤ value r) :
    2*(s.U q * Row.slope (Real.sqrt s.y) (1/s.sigma) s.U q ^ 2) ≤
      value (2 * mulU (upperU s.R l) (mulU (upperD s.R l r) (upperD s.R l r))) := by
  let D := Row.slope (Real.sqrt s.y) (1/s.sigma) s.U q
  have hd : 0 ≤ D := le_max_right _ _
  have he : s.sigma * D^2 ≤ value (mulU (upperD s.R l r) (upperD s.R l r)) := by
    have h₁ := pow_le_pow_left₀ (mul_nonneg (sqrt_nonneg _) hd)
      (s.slope_bound hbin hq hx hl hr) 2
    rw [mul_pow, sq_sqrt s.sigma_pos.le, sq (value _)] at h₁
    exact h₁.trans (le_mulU _ _)
  rw [times 2, Nat.cast_ofNat]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine (mul_le_mul_of_nonneg_right (s.bin_U hx hl) (sq_nonneg _)).trans ?_
  rw [mul_comm s.sigma, mul_assoc]
  exact (mul_le_mul_of_nonneg_left he (nonneg _)).trans (le_mulU _ _)

theorem extra_charge (hbin : Bin s.R l r) (hq : q ∈ s.Q) (hx : x ∈ s.cell q)
    (hl : value l ≤ x) (hr : x ≤ value r) :
    s.extra q/q ≤ (s.h q - s.left q) * value (density s.R l r) := by
  refine Pack.charge_root s.sigma_pos (s.prime hq) hx.2 (nonneg _) ?_
  have h₁ := s.numerator_bound hbin hq hx hl hr
  have h₂ := s.den_bound hbin hq hx hl hr
  have hx' := s.cell_pos hx
  have hη := sub_pos.mpr (s.load_lt hbin hq hx hl hr)
  have hd := pos hbin.dpos
  unfold extra Row.extra density
  dsimp only
  rw [← mul_div_assoc, ← div_le_iff₀' hx',← div_mul_eq_div_div]
  refine le_trans ?_ (le_divU _ hbin.dpos)
  exact div_le_div₀ (nonneg _) h₁ hd h₂

end Model
end Ptwo.FullPrice
