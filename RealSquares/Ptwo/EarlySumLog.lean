import Ptwo.EarlySumDefs

/-! A single trapezoid inequality pays both logarithmic mesh widths
and the discrepancy between prime-cell log lengths and reciprocals. -/

noncomputable section
open Real Finset
namespace Ptwo.Early
open Calc Fixed

private def logGap (x : ℝ) := x-1/x-2*log x

private theorem gap_der {x : ℝ} (hx : 0 < x) :
    HasDerivAt logGap ((x-1)^2/x^2) x := by
  have he := ((hasDerivAt_id' x).sub ((hasDerivAt_const x (1:ℝ)).div (hasDerivAt_id' x)
    hx.ne')).sub ((hasDerivAt_log hx.ne').const_mul 2)
  unfold logGap
  convert! he using 1
  simp only [one_mul,zero_mul]
  field_simp
  ring

theorem log_trapezoid {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    log b - log a ≤ (b-a)*(b+a)/(2*a*b) := by
  have hm : MonotoneOn logGap (Set.Ioi 0) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (f':=fun x => (x-1)^2/x^2) (convex_Ioi _)
    · exact fun x hx => (gap_der hx).continuousAt.continuousWithinAt
    · exact fun x hx => (gap_der (interior_subset hx)).hasDerivWithinAt
    · exact fun x _ => div_nonneg (sq_nonneg _) (sq_nonneg _)
  have hb := ha.trans_le hab
  have hg := hm (Set.mem_Ioi.mpr zero_lt_one) (Set.mem_Ioi.mpr (div_pos hb ha))
    ((one_le_div ha).mpr hab)
  rw [logGap,logGap,log_one,one_div_one,log_div hb.ne' ha.ne'] at hg
  have he : (b-a)*(b+a)/(2*a*b) = (b/a - 1/(b/a))/2 := by field_simp; ring
  rw [he]
  linarith only [hg]

theorem log_weight {a b : ℕ} (ha : 0 < a) (hab : a ≤ b) :
    log (value b) - log (value a) ≤ value (weight a b) := by
  have hb := ha.trans_le hab
  have hd : 0 < 2*a*b := by positivity
  refine (log_trapezoid (pos ha) (mono hab)).trans ?_
  rw [weight]
  refine le_trans ?_ (v_up _ hd)
  rw [value,value,value,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hab,Nat.cast_add]
  push_cast
  have := scale_pos
  exact le_of_eq (by field_simp)

theorem log_factor_upper {p : ℕ} (hp : p.Prime) :
    log (right p) - log (T p) ≤ 1/(p:ℝ) + 1/(2*p*((p:ℝ)-1)) := by
  have h₀ := T_pos p
  have hp₁ := sub_pos.mpr (prime_gt hp)
  have hp₀ := zero_lt_one.trans (prime_gt hp)
  have hf := zero_lt_one.trans (factor_gt hp)
  rw [right,log_mul h₀.ne' hf.ne',add_sub_cancel_left,factor,log_div hp₀.ne' hp₁.ne']
  refine (log_trapezoid hp₁ (sub_le_self _ zero_le_one)).trans_eq ?_
  field_simp
  ring

theorem log_cell_lower {p : ℕ} (hp : p.Prime) {d : ℝ} (hd : 0 < d) :
    1/(p:ℝ) ≤ log (Pack.r d p) - log (Pack.l d p) := by
  have hl := Pack.lpos hd p
  have hr := Pack.rpos hd hp
  have h := log_le_sub_one_of_pos (div_pos hl hr)
  rw [log_div hl.ne' hr.ne'] at h
  have he : Pack.l d p / Pack.r d p = 1-1/(p:ℝ) := by
    rw [div_eq_iff hr.ne']
    have h₀ := Pack.width d hp
    rw [sub_mul, one_mul, one_div, inv_mul_eq_div]
    linarith only [h₀]
  rw [he] at h
  linarith only [h]

end Ptwo.Early
