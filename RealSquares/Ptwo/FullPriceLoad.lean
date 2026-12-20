import Ptwo.FullPriceRound

/-!
# From reciprocal prime mass to the row majorant

Each reciprocal prime is charged to its entire square-root cell.
The denominator comes from the left end of the numerical panel; the
subtracted lower quadratic uses its right end.
-/

noncomputable section
open Real Finset MeasureTheory Ptwo.Fixed
namespace Ptwo.FullPrice

structure Bin (R : Rect) (l r : ℕ) : Prop where
  left : 0 < R.lo
  right : R.lo ≤ S
  lpos : 0 < l
  order : l ≤ r
  upos : 0 < upperU R l
  dpos : 0 < den R l r

namespace Model
variable (s : Model) {q v l r : ℕ} {x z : ℝ}

def load (q : ℕ) := Row.load s.Q (1/s.sigma) s.U s.V s.h q

def rowSum (q : ℕ) :=
  ∑ v ∈ s.Q, ((1/s.sigma)*s.U v - s.V q v/s.U q) * s.h v / v

theorem cell_pos {q : ℕ} (hx : x ∈ s.cell q) : 0 < x :=
  (Pack.root_pos s.sigma_pos q).trans_le hx.1

theorem coord_sq {q : ℕ} (hx : x ∈ s.cell q) :
    T q ≤ s.sigma * x^2 := by
  rw [mul_comm,← div_le_iff₀ s.sigma_pos,← s.left_sq]
  exact pow_le_pow_left₀ (Pack.root_pos s.sigma_pos q).le hx.1 2

theorem coord_U (hx : x ∈ s.cell q) :
    (1/s.sigma)*s.U q ≤ 1 + value s.R.a1 - x^2 := by
  rw [U,← mul_assoc,one_div,inv_mul_cancel₀ s.sigma_pos.ne',one_mul]
  linarith only [pow_le_pow_left₀ (s.cell_pos hx).le hx.2 2]

theorem bin_U (hx : x ∈ s.cell q) (hl : value l ≤ x) :
    s.U q ≤ s.sigma * value (upperU s.R l) := by
  have h := (s.coord_U hx)
  rw [one_div,inv_mul_eq_div,div_le_iff₀ s.sigma_pos,mul_comm] at h
  refine h.trans ?_
  rw [upperU,value_sub_max,value_add,value_S]
  refine mul_le_mul_of_nonneg_left (le_max_of_le_left ?_) s.sigma_pos.le
  have he := mulL_le l l
  rw [← sq] at he
  exact sub_le_sub_left (he.trans (pow_le_pow_left₀ (nonneg l) hl _)) _

theorem bin_V (hq : q ∈ s.Q) (hv : v ∈ s.Q) (hx : x ∈ s.cell q) (hr : x ≤ value r)
    (hz : z ∈ s.cell v) :
    s.sigma * max (cut s.R r-z^2) 0 ≤ s.V q v := by
  have hw := (s.coord_sq hx).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (s.cell_pos hx).le hr 2) s.sigma_pos.le)
  have ha := (div_le_iff₀ s.sigma_pos).mp s.cover.a2
  have he : s.sigma = s.r+s.cv := rfl
  rw [mul_max_of_nonneg _ _ s.sigma_pos.le,mul_zero,V,cut]
  exact max_le_max (by linarith only [hw,ha,he,s.coord_sq hz,s.q_T hq,s.q_T hv]) le_rfl

theorem bin_ratio (hbin : Bin s.R l r) (hq : q ∈ s.Q) (hv : v ∈ s.Q)
    (hx : x ∈ s.cell q) (hl : value l ≤ x) (hr : x ≤ value r) (hz : z ∈ s.cell v) :
    max (cut s.R r - z^2) 0 / value (upperU s.R l) ≤ s.V q v / s.U q := by
  rw [div_le_div_iff₀ (pos hbin.upos) (s.U_pos hq)]
  refine (mul_le_mul_of_nonneg_left (s.bin_U hx hl) (le_max_right _ _)).trans ?_
  rw [← mul_assoc, mul_comm _ s.sigma]
  exact mul_le_mul_of_nonneg_right (s.bin_V hq hv hx hr hz) (nonneg _)

theorem row_sum_integral (hbin : Bin s.R l r) (hq : q ∈ s.Q)
    (hx : x ∈ s.cell q) (hl : value l ≤ x) (hr : x ≤ value r) :
    s.rowSum q ≤ ∫ z in value s.R.lo..1, rowFn (value s.R.a1) (cut s.R r) (value (upperU s.R l)) z := by
  have h₀ : value s.R.lo ≤ 1 := (mono hbin.right).trans_eq value_S
  have hc := Pack.rootCells s.sigma_pos h₀ (Q:=s.Q) (fun _ h => s.prime h)
    (fun _ h => s.lo_left h) (fun _ h => (s.h_lt h).le)
  have hn : ∀ z ∈ Set.Icc (value s.R.lo) 1,
      0 ≤ rowFn (value s.R.a1) (cut s.R r) (value (upperU s.R l)) z := by
    intro z hz
    exact rowFn_nonneg (nonneg _) (cut_le _ _) (cut_U _ hbin.order) (pos hbin.upos)
      (by simpa using pow_le_pow_left₀ ((nonneg _).trans hz.1) hz.2 2)
  refine Pack.integral hc ((rowFn_cont _ _ _).intervalIntegrable _ _) hn ?_
  intro v hv z hz
  have hm := sub_le_sub (s.coord_U (q:=v) hz) (s.bin_ratio hbin hq hv hx hl hr hz)
  refine Pack.charge_root s.sigma_pos (s.prime hv) le_rfl
    (hn z ⟨(s.lo_left hv).trans hz.1,hz.2.trans (s.h_lt hv).le⟩) ?_
  change 2 * (_ * s.h v) ≤ s.h v * _
  rw [rowFn,plus,minus,mul_div_assoc]
  linarith only [mul_le_mul_of_nonneg_right hm (s.h_pos hv).le]

theorem row_sum_bound (hbin : Bin s.R l r) (hq : q ∈ s.Q)
    (hx : x ∈ s.cell q) (hl : value l ≤ x) (hr : x ≤ value r) :
    s.rowSum q ≤ value (upArea s.R - divL (downArea s.R r) (upperU s.R l)) := by
  refine (s.row_sum_integral hbin hq hx hl hr).trans ?_
  rw [integral_row,value_sub_max]
  exact le_max_of_le_left (sub_le_sub (upArea_ok hbin.right)
    ((divL_le _ hbin.upos).trans (div_le_div_of_nonneg_right
      (downArea_ok hbin.left hbin.right r) (nonneg _))))

theorem load_bound (hbin : Bin s.R l r) (hq : q ∈ s.Q)
    (hx : x ∈ s.cell q) (hl : value l ≤ x) (hr : x ≤ value r) :
    s.load q ≤ value (upperEta s.R l r) := by
  have hm : (1/s.sigma)*s.U q ≤ 1 + value s.R.a1 :=
    (s.coord_U hx).trans (sub_le_self _ (sq_nonneg _))
  have hz := (one_div_le_one_div_of_le s.zpos (s.zle hq)).trans s.cover.iz
  rw [upperEta,value_add,add_comm (value (divU _ _))]
  refine add_le_add ?_ ((div_le_div₀ (nonneg _) (s.row_sum_bound hbin hq hx hl hr)
    (pos hbin.lpos) (hl.trans hx.2)).trans (le_divU _ hbin.lpos))
  refine le_trans ?_ (le_mulU _ _)
  rw [value_add,value_S,div_eq_mul_one_div]
  exact mul_le_mul hm hz (by positivity) (by have := nonneg s.R.a1; positivity)

end Model
end Ptwo.FullPrice
