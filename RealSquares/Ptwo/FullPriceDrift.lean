import Ptwo.FullPriceLoad

/-!
# The linear term throughout a parameter rectangle

When the normalized marginal bound is below one, increasing the head
beyond the singleton threshold decreases the drift. The two branches
of upperD retain this information.
-/

noncomputable section
open Real Ptwo.Fixed
namespace Ptwo.FullPrice

variable {R : Rect} {l r : ℕ}

private theorem drift_small {a z u : ℝ} (hu : 0 < u) :
    a - max (a-z) 0/u = min a z - max (a-z) 0 * (1-u) / u := by
  rcases le_total a z with h|h
  · rw [min_eq_left h,max_eq_right (sub_nonpos.mpr h)]
    simp
  · rw [min_eq_right h,max_eq_left (sub_nonneg.mpr h)]
    field_simp
    ring

private theorem drift_large {a b z u : ℝ} (hu : 1 ≤ u) (hab : a ≤ b) :
    a - max (a-z) 0/u ≤ b - max (b-z) 0/u := by
  have h : max (b-z) 0 ≤ max (a-z) 0 + (b-a) := by
    apply max_le
    · linarith only [le_max_left (a-z) 0]
    · linarith only [le_max_right (a-z) 0,hab]
  have hp : 0 < u := zero_lt_one.trans_le hu
  have h' := le_mul_of_one_le_right (sub_nonneg.mpr hab) hu
  field_simp
  linarith only [h,h']

theorem drift_bound {a : ℝ} (hl : value R.alphaLo ≤ a) (hh : a ≤ value R.alphaHi)
    (hbin : Bin R l r) :
    max (a - max (a-value (mulU 10000061000 r)) 0 / value (upperU R l)) 0 ≤
      value (upperD R l r) := by
  let z := mulU 10000061000 r
  let u := upperU R l
  have hup := hbin.upos
  have hu := pos hup
  unfold upperD
  dsimp only
  split
  · rename_i h
    have h' : value u ≤ 1 := (mono h).trans_eq value_S
    rw [value_sub_max, drift_small hu,show value (min R.alphaHi z) =
      min (value R.alphaHi) (value z) from mono.map_min]
    refine max_le_max (sub_le_sub (min_le_min hh le_rfl) ?_) le_rfl
    refine (divL_le _ hup).trans (div_le_div_of_nonneg_right ?_ hu.le)
    refine (mulL_le _ _).trans ?_
    rw [value_sub_max, value_sub h, value_S]
    exact mul_le_mul_of_nonneg_right
      (max_le_max (sub_le_sub_right hl _) le_rfl) (sub_nonneg.mpr h')
  · rename_i h
    have h' : 1 ≤ value u := value_S.symm.trans_le (mono (le_of_not_ge h))
    rw [value_sub_max]
    refine max_le_max ((drift_large h' hh).trans (sub_le_sub_left ?_ _)) le_rfl
    exact (divL_le _ hup).trans_eq (by rw [value_sub_max])

namespace Model
variable (s : Model) {q : ℕ} {x : ℝ}

theorem root_log (hq : q ∈ s.Q) (hx : x ∈ s.cell q) (hr : x ≤ value r) :
    Real.sqrt (log q) / Real.sqrt s.sigma ≤ value (mulU 10000061000 r) := by
  have hl : 0 < lam := by norm_num [lam]
  have hf : Real.sqrt lam ≤ value 10000061000 := by
    rw [sqrt_le_iff]
    exact ⟨nonneg _,by norm_num [lam,value,S]⟩
  rw [← Real.sqrt_div (s.log_nonneg hq)]
  refine le_trans ?_ (le_mulU 10000061000 r)
  calc
    _ ≤ Real.sqrt (lam*x^2) := by
      apply sqrt_le_sqrt
      rw [div_le_iff₀ s.sigma_pos]
      exact (s.q_shift hq).trans
        ((mul_le_mul_of_nonneg_left (s.coord_sq hx) hl.le).trans_eq (by ring))
    _ ≤ _ := by
      rw [sqrt_mul hl.le,sqrt_sq (s.cell_pos hx).le]
      exact mul_le_mul hf hr (s.cell_pos hx).le (nonneg _)

theorem slope_normal (hq : q ∈ s.Q) :
    Real.sqrt s.sigma * Row.slope (Real.sqrt s.y) (1/s.sigma) s.U q =
      max (s.alpha - max (s.alpha - Real.sqrt (log q)/Real.sqrt s.sigma) 0 /
        (s.U q/s.sigma)) 0 := by
  have hs := s.sigma_pos
  have hs' := sqrt_pos.mpr hs
  have hq' := s.U_pos hq
  have he : s.alpha = Real.sqrt s.y / Real.sqrt s.sigma := sqrt_div s.y0 _
  have hp : max (s.alpha - Real.sqrt (log q)/Real.sqrt s.sigma) 0 =
      Gram.penalty (Real.sqrt s.y) q / Real.sqrt s.sigma := by
    rw [he,← sub_div,Gram.penalty,← max_div_div_right hs'.le,zero_div]
  rw [Row.slope,mul_max_of_nonneg _ _ hs'.le,mul_zero,mul_sub,hp,he]
  congr 1
  have hss := sq_sqrt hs.le
  field_simp
  rw [hss]

theorem slope_bound (hbin : Bin s.R l r) (hq : q ∈ s.Q) (hx : x ∈ s.cell q)
    (hl : value l ≤ x) (hr : x ≤ value r) :
    Real.sqrt s.sigma * Row.slope (Real.sqrt s.y) (1/s.sigma) s.U q ≤ value (upperD s.R l r) := by
  rw [s.slope_normal hq]
  refine le_trans ?_ (drift_bound s.cover.alphaLo s.cover.alphaHi hbin)
  refine max_le_max (sub_le_sub_left ?_ _) le_rfl
  have hu : s.U q / s.sigma ≤ value (upperU s.R l) :=
    (div_le_iff₀ s.sigma_pos).mpr ((s.bin_U hx hl).trans_eq (mul_comm _ _))
  exact div_le_div₀ (le_max_right _ _)
    (max_le_max (sub_le_sub_left (s.root_log hq hx hr) _) le_rfl) (div_pos (s.U_pos hq) s.sigma_pos) hu

end Model
end Ptwo.FullPrice
