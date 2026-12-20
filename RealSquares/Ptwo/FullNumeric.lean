import Ptwo.FullBounds
import Ptwo.GammaNumeric

/-! Constant prices on the analytically estimated part of the radius. -/

noncomputable section
open Real
namespace Ptwo.Full

private theorem log546 :
    0.435 ≤ log (1+0.546) ∧ log (1+0.546) ≤ 0.436 := by
  constructor
  · rw [le_log_iff_exp_le (by norm_num)]
    refine (exp_bound' (by norm_num) (by norm_num) (show 0 < 6 by decide)).trans ?_
    norm_num [Finset.sum_range_succ,Nat.factorial]
  · rw [log_le_iff_le_exp (by norm_num)]
    have h := (abs_le.mp (exp_bound (by norm_num : |(0.436:ℝ)| ≤ 1)
      (show 0 < 6 by decide))).1
    norm_num [Finset.sum_range_succ,Nat.factorial] at h
    linarith only [h]

private theorem log640 : log (1+0.64) ≤ 0.495 := by
  rw [log_le_iff_le_exp (by norm_num)]
  have h := (abs_le.mp (exp_bound (by norm_num : |(0.495:ℝ)| ≤ 1)
    (show 0 < 7 by decide))).1
  norm_num [Finset.sum_range_succ,Nat.factorial] at h
  linarith only [h]

private theorem log200 :
    0.182 ≤ log (1+0.2) ∧ log (1+0.2) ≤ 0.183 := by
  constructor
  · rw [le_log_iff_exp_le (by norm_num)]
    refine (exp_bound' (by norm_num) (by norm_num) (show 0 < 5 by decide)).trans ?_
    norm_num [Finset.sum_range_succ,Nat.factorial]
  · rw [log_le_iff_le_exp (by norm_num)]
    have h := (abs_le.mp (exp_bound (by norm_num : |(0.183:ℝ)| ≤ 1)
      (show 0 < 5 by decide))).1
    norm_num [Finset.sum_range_succ,Nat.factorial] at h
    linarith only [h]

theorem exp_ten : exp 10 < 32768 := by
  rw [show (10:ℝ) = ↑(10:ℕ)*1 by norm_num, exp_nat_mul]
  exact (pow_le_pow_left₀ (exp_pos _).le exp_one_lt_d9.le 10).trans_lt (by norm_num)

private theorem exp_small {r : ℝ} (n : ℕ) (hr : 2*n ≤ r) : exp (-r/2) ≤ 1/2.71^n := by
  have hl := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.71)
    (by linarith only [exp_one_gt_d9] : 2.71 ≤ exp 1) n
  rw [← exp_nat_mul,mul_one] at hl
  rw [neg_div,exp_neg,← one_div]
  exact one_div_le_one_div_of_le (by positivity) (hl.trans (exp_le_exp.mpr (by linarith)))

private theorem half_decay {r : ℝ} (n : ℕ) (h : 2*n ≤ r) :
    (4+2*0.2*(1+r))*exp (-r/2) ≤ (4+2*0.2*(1+2*n)) * (1/2.71^n) := by
  let u := r/2-n
  have hu : 0 ≤ u := by unfold u; linarith
  have h₀ : 0 ≤ (4:ℝ)+2*0.2*(1+2*n) := by positivity
  have he : 4+2*0.2*(1+r) ≤ (4+2*0.2*(1+2*n))*exp u := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_one_le_exp u) h₀)
    have := mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) hu
    unfold u at *
    linarith only [this,hu]
  calc
    _ ≤ (4+2*0.2*(1+2*n))*exp u * exp (-r/2) :=
      mul_le_mul_of_nonneg_right he (exp_nonneg _)
    _ = (4+2*0.2*(1+2*n))*exp (-(2*(n:ℝ))/2) := by
      rw [mul_assoc,← exp_add, show u + -r/2 = -(2*(n:ℝ))/2 by unfold u; ring]
    _ ≤ _ := mul_le_mul_of_nonneg_left (exp_small n le_rfl) h₀

variable {r : ℝ}

theorem cubic_ten (ha : RamareAkhilesh) (hr : 10 ≤ r) :
    r + 1.15 ≤ F 3 0.546 r ∧ F 3 0.546 r ≤ r + 1.22 := by
  obtain ⟨hl,hu⟩ := cubic_tight (r:=r) ha (by norm_num : (0:ℝ) ≤ 0.546)
    (by norm_num) (by linarith)
  have he := exp_small (r:=r) 5 (by norm_num; linarith)
  have hk : cubicError 0.546 ≤ 4.44 := by norm_num [cubicError]
  have hd := mul_le_mul hk he (exp_nonneg _) (by norm_num)
  constructor <;> linarith only [hl,hu,hd,log546.1,log546.2]

theorem cubic_sixteen (ha : RamareAkhilesh) (hr : 16 ≤ r) :
    r + 1.185 ≤ F 3 0.546 r ∧ F 3 0.546 r ≤ r + 1.19 := by
  obtain ⟨hl,hu⟩ := cubic (r:=r) ha (by norm_num : (0:ℝ) ≤ 0.546)
    (by norm_num) (by linarith)
  have he := exp_small (r:=r) 8 (by norm_num; linarith)
  constructor <;> linarith only [hl,hu,he,log546.1,log546.2]

theorem cubic_640 (ha : RamareAkhilesh) (hr : 32768 ≤ exp r) :
    r + 1.14 ≤ F 3 0.64 r := by
  have hr₀ : 0 ≤ r := by
    rw [← one_le_exp_iff]
    linarith
  have hs : 181 ≤ Real.sqrt (exp r) := Real.le_sqrt_of_sq_le (by linarith)
  have he : exp (-r/2) ≤ 1/181 := by
    rw [neg_div,exp_neg,exp_half,← one_div]
    exact one_div_le_one_div_of_le (by norm_num) hs
  have hk : cubicError 0.64 ≤ 4.43 := by norm_num [cubicError]
  have hd := mul_le_mul hk he (exp_nonneg _) (by norm_num)
  have hh := (cubic_tight ha (by norm_num : (0:ℝ) ≤ 0.64) (by norm_num) hr₀).1
  linarith only [hd,hh,log640]

theorem half_six (ha : RamareAkhilesh) (hr : 6 ≤ r) : r ≤ F (1/2) 0.2 r := by
  have hl := (half (r:=r) ha (by norm_num : (0:ℝ) ≤ 0.2) (by linarith)).1
  have he := half_decay (r:=r) 3 (by norm_num; linarith)
  norm_num at he
  linarith only [hl,he,log200.2]

theorem half_ten (ha : RamareAkhilesh) (hr : 10 ≤ r) : F (1/2) 0.2 r ≤ r + 1.25 := by
  have hu := (half (r:=r) ha (by norm_num : (0:ℝ) ≤ 0.2) (by linarith)).2
  have he := half_decay (r:=r) 5 (by norm_num; linarith)
  norm_num at he
  linarith only [hu,he,log200.1]

theorem half_nineteen (ha : RamareAkhilesh) (hr : 19 ≤ r) : r + 0.963 ≤ F (1/2) 0.2 r := by
  have hl := (half (r:=r) ha (by norm_num : (0:ℝ) ≤ 0.2) (by linarith)).1
  have he := half_decay (r:=r) 9 (by norm_num; linarith)
  norm_num at he
  linarith only [hl,he,log200.2]

end Ptwo.Full
