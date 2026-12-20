import Ptwo.BilHalf
import Ptwo.BilSeries

/-! Separation of distinct positive reduced frequencies and the two
square-root terms in the reciprocal-sum estimate. -/
noncomputable section
open Finset Real
open scoped BigOperators
namespace Ptwo.Bil
open Trig

abbrev Freq := ℕ × ℕ
def frequencies (S : Finset ℕ) (N : ℕ) : Finset Freq :=
  (keys S ×ˢ Icc 1 N).filter fun i ↦ i.1.Coprime i.2

def ratio (i : Freq) : ℝ := (i.2:ℝ)/i.1
def size (x P : ℝ) (i : Freq) := (H x/P)*ratio i

structure Good (R : ℝ) (i : Freq) : Prop where
  kpos : 0 < i.1
  hpos : 0 < i.2
  cp : i.1.Coprime i.2
  bound : (i.1:ℝ) ≤ R^2

variable {R x P : ℝ} {S : Finset ℕ} {N : ℕ} {i j : Freq}

lemma good_of_mem (hS : Support S R) (hi : i ∈ frequencies S N) : Good R i := by
  obtain ⟨hI,hcp⟩ := mem_filter.mp hi
  obtain ⟨hk,hn⟩ := mem_product.mp hI
  exact ⟨hS.keys.pos hk,(mem_Icc.mp hn).1,hcp,(hS.keys _ hk).2⟩

lemma Good.rpos (h : Good R i) : 0 < ratio i := by
  have hk := h.kpos
  have hn := h.hpos
  unfold ratio
  positivity

lemma Good.spos (h : Good R i) (hx : 1 ≤ x) (hp : 0 < P) : 0 < size x P i :=
  mul_pos (div_pos (H_pos hx) hp) h.rpos

lemma sep_num (hi : Good R i) (hj : Good R j) (hne : i ≠ j) :
    i.2*j.1 ≠ j.2*i.1 := by
  intro he
  have h1 : i.1 ∣ j.1 := hi.cp.dvd_of_dvd_mul_left (by rw [he];exact dvd_mul_left _ _)
  have h2 : j.1 ∣ i.1 := hj.cp.dvd_of_dvd_mul_left (by rw [← he];exact dvd_mul_left _ _)
  have hk := Nat.dvd_antisymm h1 h2
  rw [hk] at he
  exact hne (Prod.ext hk (Nat.mul_right_cancel hj.kpos he))

theorem separation (_hr : 0 < R) (hi : Good R i) (hj : Good R j) (hne : i ≠ j) :
    1/(R^2)^2 ≤ |ratio i-ratio j| := by
  have hi' : 0 < (i.1:ℝ) := by exact_mod_cast hi.kpos
  have hj' : 0 < (j.1:ℝ) := by exact_mod_cast hj.kpos
  have hnum : 1 ≤ |(i.2:ℝ)*j.1 - (j.2:ℝ)*i.1| := by
    rcases lt_or_gt_of_ne (sep_num hi hj hne) with h|h
    · have h' : (i.2:ℝ)*j.1 + 1 ≤ (j.2:ℝ)*i.1 := by exact_mod_cast h
      linarith [neg_le_abs ((i.2:ℝ)*j.1 - (j.2:ℝ)*i.1)]
    · have h' : (j.2:ℝ)*i.1 + 1 ≤ (i.2:ℝ)*j.1 := by exact_mod_cast h
      linarith [le_abs_self ((i.2:ℝ)*j.1 - (j.2:ℝ)*i.1)]
  have hden : (i.1:ℝ)*j.1 ≤ (R^2)^2 := by
    rw [sq (R^2)]
    exact mul_le_mul hi.bound hj.bound hj'.le (sq_nonneg R)
  rw [ratio,ratio,div_sub_div _ _ hi'.ne' hj'.ne',mul_comm (i.1:ℝ) (j.2:ℝ),
    abs_div,abs_of_pos (mul_pos hi' hj')]
  exact div_le_div₀ (by linarith) hnum (by positivity) hden

lemma center_range (hx : 1 ≤ x) : (H x)^2 ≤ X x ∧ X x ≤ (4/3)^2*(H x)^2 := by
  unfold X H
  constructor <;> nlinarith

lemma center_pos (hx : 1 ≤ x) : 0 < X x := lt_of_lt_of_le
  (sq_pos_of_pos (H_pos hx)) (center_range hx).1

def gapPhase (x : ℝ) (i j : Freq) := X x * (ratio i - ratio j)

lemma phase_ne (hx : 1 ≤ x) (hr : 0 < R) (hi : Good R i) (hj : Good R j) (hne : i ≠ j) :
    gapPhase x i j ≠ 0 := mul_ne_zero (center_pos hx).ne'
      (abs_pos.mp (lt_of_lt_of_le (by positivity) (separation hr hi hj hne)))

lemma phase_sqrt_upper (hx : 1 ≤ x) (hp : 0 < P) (hi : Good R i) (hj : Good R j) :
    Real.sqrt (|gapPhase x i j|/P) ≤
      (4/3)*Real.sqrt (H x)*(Real.sqrt (size x P i) + Real.sqrt (size x P j)) := by
  have hh := H_pos hx
  have hsi := hi.spos hx hp
  have hsj := hj.spos hx hp
  have h₁ : |ratio i-ratio j| ≤ ratio i + ratio j := by
    simpa only [abs_of_pos hi.rpos,abs_of_pos hj.rpos] using abs_sub (ratio i) (ratio j)
  rw [gapPhase,abs_mul,abs_of_pos (center_pos hx),Real.sqrt_le_iff]
  refine ⟨by positivity,?_⟩
  calc
    _ ≤ ((4/3)^2*(H x)^2)*(ratio i + ratio j)/P :=
      div_le_div_of_nonneg_right (mul_le_mul (center_range hx).2 h₁ (abs_nonneg _) (by positivity)) hp.le
    _ = (4/3*Real.sqrt (H x))^2 * (size x P i + size x P j) := by
      rw [mul_pow (4/3:ℝ),Real.sq_sqrt hh.le]
      unfold size
      ring
    _ ≤ _ := by
      rw [mul_pow (4/3*Real.sqrt (H x))]
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      rw [add_sq,Real.sq_sqrt hsi.le,Real.sq_sqrt hsj.le]
      linarith [mul_nonneg (Real.sqrt_nonneg (size x P i)) (Real.sqrt_nonneg (size x P j))]

lemma phase_sqrt_lower (hx : 1 ≤ x) (hp : 0 < P) (hr : 0 < R)
    (hi : Good R i) (hj : Good R j) (hne : i ≠ j) :
    1/Real.sqrt (|gapPhase x i j|/P) ≤ R^2 * Real.sqrt P / H x := by
  have hh := H_pos hx
  have hp' := Real.sqrt_pos.mpr hp
  have h : H x / (R^2 * Real.sqrt P) ≤ Real.sqrt (|gapPhase x i j|/P) := by
    apply Real.le_sqrt_of_sq_le
    rw [gapPhase,abs_mul,abs_of_pos (center_pos hx),div_pow,mul_pow (R^2),Real.sq_sqrt hp.le]
    calc
      _ = ((H x)^2*(1/(R^2)^2))/P := by field_simp
      _ ≤ _ := div_le_div_of_nonneg_right
        (mul_le_mul (center_range hx).1 (separation hr hi hj hne)
          (by positivity) (center_pos hx).le) hp.le
  exact (one_div_le_one_div_of_le (by positivity) h).trans_eq (by field_simp)

end Ptwo.Bil
