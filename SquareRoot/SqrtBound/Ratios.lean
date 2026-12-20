import SqrtBound.Eligible
import SqrtBound.DoubleSieve

/-! Counting rational frequencies in short intervals, with all multiplicities.
The offset zero is included in exactly the same count. -/
noncomputable section
open Finset
namespace RootSieve

abbrev Label := Triple × ℕ

def offsets (r : ℝ) := Icc (- (⌊r⌋₊ : ℤ)) (⌊r⌋₊ : ℤ)

lemma mem_offsets {j : ℤ} {r : ℝ} (h : |(j:ℝ)| ≤ r) : j ∈ offsets r := by
  have hn : (j.natAbs:ℝ) = |(j:ℝ)| := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  have hl := Nat.le_floor (hn.trans_le h)
  exact mem_Icc.mpr (by omega)
lemma card_offsets {r : ℝ} (hr : 0 ≤ r) :
    ((offsets r).card:ℝ) ≤ 2*r+1 := by
  rw [offsets, card_signed]
  gcongr
  exact Nat.floor_le hr

namespace Frame
variable (s : Frame)

def y (i : Label) : ℝ := Real.sqrt (i.2*s.C / (s.L * den i.1))

lemma y_sq (i : Label) : (s.y i)^2 = i.2*s.C / (s.L*den i.1) := by
  have := s.Cpos
  have := s.Lpos
  exact Real.sq_sqrt (by positivity)

lemma y_range {i : Label} (hv : valid s.N s.D i.1) (hl : i.2 ∈ dual s.L) :
    |s.y i| ≤ 32 := by
  have hL := s.Lpos
  have hC := s.Cpos
  have hd := (s.den_range hv).1
  have hp : 0 < (den i.1:ℝ) := by exact_mod_cast (s.pos_triple hv).2.2.2
  have he := (mem_dual hl).2.2
  rw [y, abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_le_iff]
  refine ⟨by norm_num, ?_⟩
  calc
    _ ≤ 128*s.L*s.C / (s.L*(s.C/4)) :=
      div_le_div₀ (by positivity) (by gcongr) (by positivity) (by gcongr)
    _ ≤ _ := by field_simp; norm_num

def determinant (i j : Label) : ℤ := (i.2:ℤ)*den j.1 - (j.2:ℤ)*den i.1

lemma det_bound {A : Finset Triple} (hA : s.Good A)
    {X : ℝ} (hX : 0 < X) {i j : Label}
    (hi : i ∈ A ×ˢ dual s.L) (hj : j ∈ A ×ˢ dual s.L)
    (h : |s.y i - s.y j| ≤ 1/X) :
    |(determinant i j:ℝ)| ≤ 1024*s.C*s.L/X := by
  obtain ⟨hi,hl⟩ := mem_product.mp hi
  obtain ⟨hj,hl'⟩ := mem_product.mp hj
  have hv := hA _ hi
  have hv' := hA _ hj
  have hd := (s.den_range hv).2
  have hd' := (s.den_range hv').2
  have hc : 0 < (den i.1:ℝ) := by exact_mod_cast (s.pos_triple hv).2.2.2
  have hc' : 0 < (den j.1:ℝ) := by exact_mod_cast (s.pos_triple hv').2.2.2
  have hC := s.Cpos
  have hL := s.Lpos
  have hsum : |s.y i + s.y j| ≤ 64 :=
    (abs_add_le _ _).trans (by linarith only [s.y_range (i := i) hv hl, s.y_range (i := j) hv' hl'])
  have hid : (determinant i j : ℝ) =
      (s.y i - s.y j)*(s.y i + s.y j)*s.L*den i.1*den j.1/s.C := by
    rw [mul_comm (s.y i - s.y j), ← sq_sub_sq, s.y_sq, s.y_sq]
    unfold determinant
    push_cast
    field_simp
  rw [hid, abs_div, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos hc, abs_of_pos hc',
    abs_of_pos hL, abs_of_pos hC]
  calc
    _ ≤ 1/X*64*s.L*(4*s.C)*(4*s.C)/s.C := by gcongr
    _ = _ := by field_simp; ring

lemma product_bound (hT : 4 ≤ s.T) {i j : Label} (hl : i.2 ∈ dual s.L)
    (hv : valid s.N s.D j.1) : ((i.2 * den j.1 : ℕ):ℝ) ≤ s.T^8 := by
  have h := s.Tpos
  have h₁ := (mem_dual hl).2.2
  have h₂ := (s.den_range hv).2
  rw [Nat.cast_mul]
  calc
    _ ≤ 128 * s.L * (4*s.C) := by have := s.Lpos; gcongr
    _ ≤ 128 * s.T^2 * (4*s.T) := by have := s.Cpos; gcongr; exact s.l_le_T_sq; exact s.c_le_T
    _ = s.T^3 * 512 := by ring
    _ ≤ s.T^3 * s.T^5 := by
      have hr : 512 ≤ s.T^5 := by
        apply le_trans _ (pow_le_pow_left₀ (by norm_num) hT 5)
        norm_num
      gcongr
    _ = _ := by ring

end Frame
end RootSieve
