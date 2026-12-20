import Ptwo.HighSchedule

/-! Log-coordinate drift bounds for every point in a Mertens cell. -/
noncomputable section
open Real Finset
namespace Ptwo.High
open Fixed

lemma value_hi (s : Scene) (n : ℕ) : value (n*s.hi) = n/10000 * value s.h1 := by
  unfold Scene.h1 value micro
  push_cast
  ring

lemma value_lo (s : Scene) (n : ℕ) : value (n*s.lo) = n/10000 * value s.h0 := by
  unfold Scene.h0 value micro
  push_cast
  ring

variable {s : Scene} {x Z t : ℝ} {p l r : ℕ}

private lemma drift_pi (hrs : Rosser23) (hax : AxlerProduct) (hp : p.Prime) {c : ℝ}
    (hc : 0.0002 ≤ c) (he : Real.log p < 18 → 2/Real.sqrt p ≤ c) :
    right p ≤ Real.log p + c := by
  have hp0 := zero_lt_one.trans (prime_gt hp)
  rw [← closed_prime hp]
  rcases lt_or_ge (Real.log p) 18 with h|h
  · have hi := (Real.log_lt_iff_lt_exp hp0).mp h
    exact (hrs p (by exact_mod_cast hp.two_le) (hi.le.trans Product.exp18hi)).2.le.trans
      (add_le_add_right (he h) _)
  · have hi := (Real.le_log_iff_exp_le hp0).mp h
    have h' := (Product.large_closed hax (Product.exp18lo.le.trans hi)
      (by linarith : 17.95 ≤ Real.log p)).1
    linarith [(abs_le.mp h').2]

private lemma drift_num {c : ℝ} {n : ℕ} (hc : 0 < c)
    (hnum : (2/c)^2 ≤ (2.71:ℝ)^n) (hp : p.Prime) (hlog : (n:ℝ) ≤ Real.log p) :
    2/Real.sqrt p ≤ c := by
  have hp0 := zero_lt_one.trans (prime_gt hp)
  have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.71)
    (by linarith [Real.exp_one_gt_d9] : (2.71:ℝ) ≤ Real.exp 1) n
  rw [← Real.exp_nat_mul,mul_one] at h
  have he := hnum.trans (h.trans ((Real.le_log_iff_exp_le hp0).mp hlog))
  rw [div_le_iff₀ (Real.sqrt_pos.mpr hp0),mul_comm]
  exact (div_le_iff₀ hc).mp (Real.le_sqrt_of_sq_le he)

lemma drift_bound (hrs : Rosser23) (hax : AxlerProduct) (h : Applies s x Z)
    (hp : p ∈ marks x) (ht : t ∈ cell x p) (hl : value l ≤ t) :
    t - value (drift s l) ≤ Real.log p/L x := by
  have hd := (cell_log hrs hax h.hl hp ht).2
  have h₀ : t*L x ≤ Real.log p + 0.045 := by split at hd <;> linarith
  have hL := h.lpos
  have hh : 1 ≤ value s.h1 * L x := (div_le_iff₀ hL).mp h.h_upper
  have he (n : ℕ) (hn : n*s.hi ≤ l) : n/10000-0.045 ≤ Real.log p := by
    have hm := (mono hn).trans hl
    rw [value_hi] at hm
    linarith only [h₀,mul_le_mul_of_nonneg_right hm hL.le,
      mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ (n:ℝ)/10000)]
  have hp' := (mem_marks.mp hp).1
  have aux (n : ℕ) (hc : right p ≤ Real.log p + n/10000) :
      t-value (n*s.hi) ≤ Real.log p/L x := by
    have ht' := ht.2
    rw [Pack.r,le_div_iff₀ hL] at ht'
    rw [value_hi,le_div_iff₀ hL]
    linarith only [ht',hc,mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ (n:ℝ)/10000)]
  unfold drift
  split
  · rename_i hn
    have h18 := he 180450 hn
    norm_num at h18
    exact aux 2 (drift_pi hrs hax hp' (by norm_num) (fun hlt ↦ by linarith))
  split
  · rename_i hn
    have h15 := he 150450 hn
    norm_num at h15
    exact aux 12 (drift_pi hrs hax hp' (by norm_num) (fun _ ↦
      drift_num (n:=15) (by norm_num) (by norm_num) hp' (by norm_num;linarith)))
  split
  · rename_i hn
    have h12 := he 120450 hn
    norm_num at h12
    exact aux 51 (drift_pi hrs hax hp' (by norm_num) (fun _ ↦
      drift_num (n:=12) (by norm_num) (by norm_num) hp' (by norm_num;linarith)))
  split
  · rename_i hn
    have h9 := he 90450 hn
    norm_num at h9
    exact aux 230 (drift_pi hrs hax hp' (by norm_num) (fun _ ↦
      drift_num (n:=9) (by norm_num) (by norm_num) hp' (by norm_num;linarith)))
  · rw [value_hi,le_div_iff₀ hL]
    norm_num
    linarith only [h₀,hh]

lemma p_range (hrs : Rosser23) (hax : AxlerProduct) (h : Applies s x Z)
    (hp : p ∈ marks x) (ht : t ∈ cell x p) (hl : value l ≤ t) (hr : t ≤ value r) :
    value (pLo s l) ≤ Real.log p/L x ∧ Real.log p/L x ≤ value (pHi s r) := by
  have hL := h.lpos
  have hzero : 0 ≤ Real.log p/L x :=
    div_nonneg (Real.log_nonneg (prime_gt (mem_marks.mp hp).1).le) hL.le
  rw [pLo,pHi,value_max,value_sub_max,value_min,value_add,value_S,
    show value 3500000000 = 0.35 by norm_num [value,S],value_hi]
  refine ⟨max_le ((le_div_iff₀ hL).mpr (mem_marks.mp hp).2.1)
    (max_le ((sub_le_sub hl le_rfl).trans ?_) hzero),le_min
    ((div_le_one hL).mpr (mem_marks.mp hp).2.2.le) ?_⟩
  · exact drift_bound hrs hax h hp ht hl
  · have hh := (cell_log hrs hax h.hl hp ht).1
    have h' := (div_le_iff₀ hL).mp h.h_upper
    rw [div_le_iff₀ hL]
    norm_num
    linarith only [hh,h',mul_le_mul_of_nonneg_right hr hL.le]

end Ptwo.High
