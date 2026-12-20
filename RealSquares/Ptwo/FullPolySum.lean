import Ptwo.FullPoly

/-! Certification of the polynomial moment sums in the two meshes. -/

noncomputable section
open Real Finset Ptwo.Fixed
namespace Ptwo.Full.Table

variable {r : ℝ} {b p n : ℕ}

theorem mon_sum_bounds {p D : ℕ} (hp : 0 < p) (hD : 0 < D) (a n b k : ℕ) :
    let u := ∑ d ∈ Icc 1 n, value (unit d) * ((a:ℝ)/D * ((b:ℝ)*d/p)^k)
    value (a*mon n k*b^k/(D*p^k)) ≤ u ∧ u ≤ value (a*mon n k*b^k/(D*p^k)+1) := by
  have he : ∑ d ∈ Icc 1 n, value (unit d) * ((a:ℝ)/D * ((b:ℝ)*d/p)^k) =
      (a:ℝ)/D * (value (mon n k)*((b:ℝ)/p)^k) := by
    rw [← value_mon n b p k, mul_sum]
    exact sum_congr rfl fun d _ => mul_left_comm _ _ _
  rw [he]
  exact mon_bounds hp hD a n b k

namespace Mesh
variable (h : Mesh r b p)
include h

theorem cubicLo_ok :
    value (cubicLo (pre (p/b)) b p) ≤ F 3 0.64 r := by
  have h₁ := (mon_sum_bounds h.hp (by decide : 0 < 5625) 2048 (p/b) b 6).1
  have h₂ := (mon_sum_bounds h.hp (by decide : 0 < 25) 16 (p/b) b 3).2
  have h₃ := (mon_sum_bounds h.hp (by decide : 0 < 140625) 16384 (p/b) b 9).2
  norm_num only [Nat.cast_ofNat] at h₁ h₂ h₃
  have hl := h.lower (k:=3) (by norm_num : (0:ℝ) ≤ 0.64) _ (fun d hd => h.cubic_low_atom hd)
  simp only [mul_sub,mul_add,mul_one,sum_sub_distrib,sum_add_distrib] at hl
  rw [cubicLo,value_sub_max,max_le_iff]
  refine ⟨?_,F_nonneg _ _ (by norm_num)⟩
  rw [value_add,pre_zero,value_add]
  change _ + value (2048*mon (p/b) 6*b^6/(5625*p^6)) -
    (value (16*mon (p/b) 3*b^3/(25*p^3)+1) +
      value (16384*mon (p/b) 9*b^9/(140625*p^9)+1)) ≤ _
  exact (sub_le_sub (add_le_add le_rfl h₁) (add_le_add h₂ h₃)).trans hl

theorem cubicHi_ok :
    F 3 0.546 r ≤ value (cubicHi (pre (p/b)) b p) := by
  have h₁ := (mon_sum_bounds (Nat.succ_pos p) (by decide : 0 < 250000) 74529 (p/b) b 6).2
  have h₂ := (mon_sum_bounds (Nat.succ_pos p) (by decide : 0 < 500) 273 (p/b) b 3).1
  norm_num only [Nat.cast_succ,Nat.cast_ofNat] at h₁ h₂
  have hu := h.upper (k:=3) (by norm_num : (0:ℝ) ≤ 0.546) _ (fun d hd => h.cubic_high_atom hd)
  simp only [mul_sub,mul_add,mul_one,sum_sub_distrib,sum_add_distrib] at hu
  rw [cubicHi,value_sub_max,value_add,value_add,pre_zero]
  apply le_max_of_le_left
  refine hu.trans ?_
  rw [sub_add_eq_add_sub,add_right_comm]
  exact sub_le_sub (add_le_add le_rfl h₁) h₂

theorem halfHi_ok :
    F (1/2) 0.2 r ≤ value (halfHi (pre (p/b)) b p) := by
  have h₁ := (mon_sum_bounds (Nat.succ_pos p) (by decide : 0 < 12) 1 (p/b) b 2).2
  have h₂ := (mon_sum_bounds (Nat.succ_pos p) (by decide : 0 < 4) 1 (p/b) b 1).1
  norm_num only [Nat.cast_succ,Nat.cast_ofNat,Nat.cast_one,one_mul,pow_one] at h₁ h₂
  have hu := h.upper (k:=1/2) (by norm_num : (0:ℝ) ≤ 0.2) _ (fun d hd => h.half_high_atom hd)
  simp only [mul_sub,mul_add,mul_one,pow_one,sum_sub_distrib,sum_add_distrib] at hu
  rw [halfHi,value_sub_max,value_add,value_add,pre_zero]
  apply le_max_of_le_left
  refine hu.trans ?_
  rw [sub_add_eq_add_sub,add_right_comm]
  exact sub_le_sub (add_le_add le_rfl h₁) h₂

theorem halfLo_ok :
    value (halfLo (pre (p/b))) ≤ F (1/2) 0.2 r := by
  have h₁ := (value_floor (n:=5*(pre (p/b)).m0) (by decide : 0 < 6)).1
  have hu := h.lower (k:=1/2) (by norm_num : (0:ℝ) ≤ 0.2) _ (fun d hd => h.half_low_atom hd)
  rw [← sum_mul, ← pre_zero] at hu
  refine h₁.trans (le_trans ?_ hu)
  rw [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_ofNat,value]
  exact le_of_eq (by ring)

end Mesh
end Ptwo.Full.Table
