import Ptwo.Defs
import Mathlib.Tactic.FieldSimp

/-! Directed nonnegative fixed-point arithmetic at scale 10¹⁰. -/

namespace Ptwo.Fixed

def S : ℕ := 10000000000
noncomputable def value (a : ℕ) : ℝ := a / (S:ℝ)

def divUp (n d : ℕ) := (n+d-1)/d
def mulL (a b : ℕ) := a*b/S
def mulU (a b : ℕ) := divUp (a*b) S
def divL (a b : ℕ) := a*S/b
def divU (a b : ℕ) := divUp (a*S) b
def sqrtL (a : ℕ) := Nat.sqrt (a*S)
def sqrtU (a : ℕ) := Nat.sqrt (a*S) + 1

theorem S_pos : 0 < S := by decide
theorem scale_pos : 0 < (S:ℝ) := by exact_mod_cast S_pos
theorem nonneg (a : ℕ) : 0 ≤ value a := div_nonneg (Nat.cast_nonneg _) scale_pos.le
theorem pos {a : ℕ} (ha : 0 < a) : 0 < value a := div_pos (by positivity) scale_pos

@[simp] theorem value_zero : value 0 = 0 := by simp [value]
@[simp] theorem value_S : value S = 1 := div_self scale_pos.ne'
@[simp] theorem value_add (a b : ℕ) : value (a+b) = value a + value b := by
  simp [value,add_div]
theorem value_sub {a b : ℕ} (h : b ≤ a) : value (a-b) = value a - value b := by
  rw [value,value,value,Nat.cast_sub h,sub_div]
@[simp] theorem value_le {a b : ℕ} : value a ≤ value b ↔ a ≤ b := by
  rw [value,value,div_le_div_iff_of_pos_right scale_pos,Nat.cast_le]
@[simp] theorem value_lt {a b : ℕ} : value a < value b ↔ a < b := by
  rw [value,value,div_lt_div_iff_of_pos_right scale_pos,Nat.cast_lt]
theorem mono : Monotone value := fun _ _ h => value_le.mpr h

theorem value_sub_max (a b : ℕ) : value (a-b) = max (value a - value b) 0 := by
  rcases le_total b a with h|h
  · rw [value_sub h,max_eq_left (sub_nonneg.mpr (mono h))]
  · rw [Nat.sub_eq_zero_of_le h,value_zero,max_eq_right (sub_nonpos.mpr (mono h))]

theorem floor_le (n : ℕ) {d : ℕ} (hd : 0 < d) : ((n/d:ℕ):ℝ) ≤ n/(d:ℝ) := by
  rw [le_div_iff₀ (by positivity)]
  exact_mod_cast Nat.div_mul_le_self n d

theorem le_ceil (n : ℕ) {d : ℕ} (hd : 0 < d) : (n:ℝ)/d ≤ divUp n d := by
  rw [div_le_iff₀ (by positivity)]
  have h := Nat.lt_div_mul_add (a:=n+d-1) hd
  unfold divUp
  exact_mod_cast (show n ≤ (n+d-1)/d*d by omega)

theorem mulL_le (a b : ℕ) : value (mulL a b) ≤ value a * value b := by
  unfold value mulL
  refine (div_le_div_of_nonneg_right (floor_le _ S_pos) scale_pos.le).trans_eq ?_
  rw [Nat.cast_mul]
  ring

theorem le_mulU (a b : ℕ) : value a * value b ≤ value (mulU a b) := by
  unfold value mulU
  refine le_trans ?_ (div_le_div_of_nonneg_right (le_ceil _ S_pos) scale_pos.le)
  rw [Nat.cast_mul]
  exact le_of_eq (by ring)

theorem divL_le (a : ℕ) {b : ℕ} (hb : 0 < b) : value (divL a b) ≤ value a / value b := by
  unfold value divL
  refine (div_le_div_of_nonneg_right (floor_le _ hb) scale_pos.le).trans_eq ?_
  have := scale_pos
  rw [Nat.cast_mul]
  field_simp

theorem le_divU (a : ℕ) {b : ℕ} (hb : 0 < b) : value a / value b ≤ value (divU a b) := by
  unfold value divU
  refine le_trans ?_ (div_le_div_of_nonneg_right (le_ceil _ hb) scale_pos.le)
  have := scale_pos
  rw [Nat.cast_mul]
  field_simp
  exact le_rfl

theorem sqrtL_le (a : ℕ) : value (sqrtL a) ≤ Real.sqrt (value a) := by
  apply Real.le_sqrt_of_sq_le
  have := scale_pos
  unfold value sqrtL
  field_simp
  exact_mod_cast ((Nat.sqrt_le' (a*S)).trans_eq (Nat.mul_comm _ _))

theorem le_sqrtU (a : ℕ) : Real.sqrt (value a) ≤ value (sqrtU a) := by
  rw [Real.sqrt_le_iff]
  refine ⟨nonneg _,?_⟩
  have := scale_pos
  unfold value sqrtU
  field_simp
  exact_mod_cast (Nat.lt_succ_sqrt' (a*S)).le

end Ptwo.Fixed
