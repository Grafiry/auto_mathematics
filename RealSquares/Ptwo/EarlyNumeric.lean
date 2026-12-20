import Ptwo.EarlyTotal

/-! Rounding of the outer endpoints, cell widths and translation error. -/
noncomputable section
open Real Finset
namespace Ptwo.Early
open Fixed Calc

lemma iter_le {x : ℕ} (n : ℕ) :
    value (iterLo x n) ≤ value x ^ (2^n:ℕ) := by
  induction n with
  | zero => simp [iterLo]
  | succ n ih =>
    rw [pow_succ,pow_mul,iterLo]
    exact (mulL_le _ _).trans (by rw [sq];exact mul_self_le_mul_self (nonneg _) ih)

lemma iter_ge {x : ℕ} (h : S ≤ x) (n : ℕ) : S ≤ iterLo x n := by
  induction n with
  | zero => exact h
  | succ n ih =>
    simp only [iterLo,sqLo,mulL]
    exact (Nat.le_div_iff_mul_le S_pos).mpr (Nat.mul_le_mul ih ih)

lemma exp_estimate (x : ℕ) : value (expLo x) ≤ exp (value x) := by
  let D := 262144
  have hd : 0 < D := by decide
  have he : value (S + x/D) ≤ exp (value x / (D:ℝ)) := by
    rw [value_add,value_S,add_comm]
    exact (add_le_add (v_floor _ hd) le_rfl).trans (Real.add_one_le_exp _)
  apply (iter_le (x:=S+x/262144) 18).trans
  apply (pow_le_pow_left₀ (nonneg _) he _).trans
  rw [← Real.exp_nat_mul, show 2^18 = D by rfl, mul_div_cancel₀ _ (by positivity)]

lemma neg_exp {x : ℝ} {n : ℕ} (hx : value n ≤ x) :
    exp (-x) ≤ value (negExpHi n) := by
  let u := min n (30*S)
  have h₀ : 0 < expLo u := S_pos.trans_le (iter_ge (Nat.le_add_right S _) 18)
  have h₁ := (exp_estimate u).trans (exp_le_exp.mpr ((Fixed.mono (min_le_left n _)).trans hx))
  rw [Real.exp_neg,← one_div]
  exact (one_div_le_one_div_of_le (pos h₀) h₁).trans
    (by simpa only [value_S,negExpHi,u] using le_divU S h₀)

lemma texp_hi {x : ℝ} {n : ℕ} (hx : value n ≤ x) :
    2/Real.sqrt (exp x) ≤ value (twoExp n) := by
  have hh := (v_floor n (by decide : (0:ℕ) < 2)).trans
    (show value n / ((2:ℕ):ℝ) ≤ x/2 by norm_num; exact div_le_div_of_nonneg_right hx (by norm_num))
  have he : Real.sqrt (exp x) = exp (x/2) := by
    rw [← Real.sqrt_sq (exp_pos (x/2)).le,sq,← exp_add,add_halves]
  rw [twoExp,v_multiple,Nat.cast_ofNat,he,div_eq_mul_inv,← Real.exp_neg]
  exact mul_le_mul_of_nonneg_left (neg_exp hh) (by norm_num)

lemma two_root (v : Run) (hp : 0 < v.pmin) :
    2 / Real.sqrt (v.pmin:ℝ) ≤ value (twoRoot v) := by
  have he := sqrtL_le (v.pmin*S)
  rw [v_multiple,value_S,mul_one] at he
  have h₀ : 0 < sqrtL (v.pmin*S) := by
    unfold sqrtL
    rw [Nat.sqrt_pos]
    exact Nat.mul_pos (Nat.mul_pos hp S_pos) S_pos
  exact (div_le_div_of_nonneg_left (by norm_num) (pos h₀) he).trans
    (by simpa only [v_multiple,value_S,Nat.cast_ofNat,mul_one,twoRoot] using le_divU (2*S) h₀)

lemma pos_arg {x : ℝ} (hx : 0 ≤ x) {n m : ℕ} (h : value n - value m ≤ x) :
    value (n-m) ≤ x := by rw [value_sub_max]; exact max_le h hx

lemma mark_logs (hr : Rosser23) (ha : AxlerProduct) {y : ℝ} (hy : 2 < y) :
    T y ≤ log y + (0.0002+2/Real.sqrt y) ∧ log y ≤ T y+0.0002 := by
  have hy₀ : 0 < y := by linarith
  have hs : 0 ≤ 2 / Real.sqrt y := by positivity
  rcases le_total (exp 18) y with h|h
  · have hh := abs_sub_le_iff.mp (Product.large_open ha h).1
    constructor <;> linarith only [hh.1,hh.2,hs]
  · have hh := Product.small_open hr hy (h.trans Product.exp18hi)
    constructor <;> linarith only [hh.1,hh.2]

lemma mark_closed (hr : Rosser23) (ha : AxlerProduct) {y : ℝ} (hy : 2 < y) :
    closedT y ≤ log y + (0.0002+2/Real.sqrt y) ∧ log y ≤ closedT y+0.0002 := by
  have hy₀ : 0 < y := by linarith
  have hs : 0 ≤ 2 / Real.sqrt y := by positivity
  rcases le_total (exp 18) y with h|h
  · have he := (le_log_iff_exp_le hy₀).mpr h
    have hh := abs_sub_le_iff.mp (Product.large_closed ha (Product.exp18lo.le.trans h)
      (by linarith only [he])).1
    constructor <;> linarith only [hh.1,hh.2,hs]
  · have hh := hr y hy.le (h.trans Product.exp18hi)
    constructor <;> linarith only [hh.1,hh.2]

end Ptwo.Early
