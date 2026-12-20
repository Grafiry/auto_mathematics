import Ptwo.FullPriceIntegral

/-! Directed evaluation of both areas using scaled natural numbers. -/

noncomputable section
open Real Ptwo.Fixed
namespace Ptwo.FullPrice

theorem times (n a : ℕ) : value (n*a) = n * value a := Full.Table.value_mul n a

theorem thirds (n : ℕ) : value (n/3) ≤ value n/3 ∧ value n/3 ≤ value (n/3+1) := by
  have h := Full.Table.value_floor (n:=n) (by decide : 0 < 3)
  rw [show value n / 3 = (n:ℝ)/3/S by rw [value,div_right_comm]]
  simpa using h

theorem cube_lo (n : ℕ) : value (mulL (mulL n n) n) ≤ value n ^ 3 := by
  rw [pow_succ,sq]
  exact (mulL_le _ _).trans (mul_le_mul_of_nonneg_right (mulL_le _ _) (nonneg _))

theorem cube_hi (n : ℕ) : value n ^ 3 ≤ value (mulU (mulU n n) n) := by
  rw [pow_succ,sq]
  exact (mul_le_mul_of_nonneg_right (le_mulU _ _) (nonneg _)).trans (le_mulU _ _)

variable {R : Rect}

theorem upArea_ok (hl : R.lo ≤ S) :
    posArea (value R.lo) (value R.a1) ≤ value (upArea R) := by
  rw [upArea,value_sub_max]
  apply le_max_of_le_left
  rw [value_add,times 2 (mulU _ _),times 2 R.lo]
  have h₁ := (thirds (4*S+2*mulU (mulU R.lo R.lo) R.lo)).2
  rw [value_add,times 4,times 2,value_S] at h₁
  have h₂ := le_mulU (S-R.lo) R.a1
  rw [value_sub hl,value_S] at h₂
  norm_num only [Nat.cast_ofNat] at h₁ ⊢
  unfold posArea
  linarith only [h₁,h₂,cube_hi R.lo]

def cut (R : Rect) (r : ℕ) := 1 - value r ^ 2 - value R.a2

theorem cut_le (R : Rect) (r : ℕ) : cut R r ≤ 1 := by
  unfold cut
  linarith only [sq_nonneg (value r),nonneg R.a2]

theorem cut_U (R : Rect) {l r : ℕ} (hlr : l ≤ r) :
    cut R r ≤ value (upperU R l) := by
  rw [upperU,value_sub_max,value_add,value_S]
  apply le_max_of_le_left
  have h := mulL_le l l
  rw [← sq] at h
  unfold cut
  linarith only [nonneg R.a2,nonneg R.a1,h,pow_le_pow_left₀ (nonneg _) (mono hlr) 2]

theorem downArea_ok (hl : 0 < R.lo) (hle : R.lo ≤ S) (r : ℕ) :
    value (downArea R r) ≤ ∫ z in value R.lo..1, minus (cut R r) z := by
  have hl' : value R.lo ≤ 1 := (mono hle).trans_eq value_S
  have h₀ := intervalIntegral.integral_nonneg (μ:=MeasureTheory.volume) hl'
    (fun z _ => minus_nonneg (cut R r) z)
  let v := S - (mulU r r + R.a2)
  by_cases hv : mulU R.lo R.lo ≤ v
  · have hp : value R.lo^2 ≤ value v := by
      rw [sq]; exact (le_mulU R.lo R.lo).trans (mono hv)
    have hvp := (sq_pos_of_pos (pos hl)).trans_le hp
    have hv₁ : value v ≤ cut R r := by
      unfold v
      rw [value_sub_max,value_add,value_S] at hvp ⊢
      rw [max_eq_left (by rcases lt_max_iff.mp hvp with h|h; exact h.le; exact (lt_irrefl _ h).elim)]
      unfold cut
      linarith only [le_mulU r r]
    change value (if mulU R.lo R.lo ≤ v then
      (4*mulL v (sqrtL v)+2*mulL (mulL R.lo R.lo) R.lo)/3 - 2*mulU v R.lo else 0) ≤ _
    rw [ite_eq_left hv,value_sub_max]
    refine max_le (le_trans ?_ (integral_minus hp hv₁ (cut_le R r))) h₀
    have h₁ := (thirds (4*mulL v (sqrtL v)+2*mulL (mulL R.lo R.lo) R.lo)).1
    rw [value_add,times 4,times 2] at h₁
    have h₂ := (mulL_le v (sqrtL v)).trans
      (mul_le_mul_of_nonneg_left (sqrtL_le v) (nonneg _))
    rw [times 2 (mulU _ _)]
    norm_num only [Nat.cast_ofNat] at h₁ ⊢
    unfold negArea
    linarith only [h₁,h₂,cube_lo R.lo,le_mulU v R.lo]
  · unfold downArea
    simp only [show S-(mulU r r+R.a2)=v from rfl,ite_eq_right hv,value_zero]
    exact h₀

end Ptwo.FullPrice
