import Ptwo.Defs
import Ptwo.GammaNumeric
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.GCongr

/-! Consecutive Mertens-product cells. All endpoint conventions use real arguments. -/
noncomputable section
open Finset Real
namespace Ptwo

def below (x : ℝ) := Nat.primesBelow ⌈x⌉₊
def factor (p : ℕ) : ℝ := (p:ℝ) / ((p:ℝ)-1)
def T (x : ℝ) : ℝ := eg⁻¹ * ∏ p ∈ below x, factor p
def closedT (x : ℝ) : ℝ := eg⁻¹ * ∏ p ∈ Nat.primesLE ⌊x⌋₊, factor p
def right (p : ℕ) : ℝ := T p * factor p
def V (x : ℝ) : ℝ := (eg * T x)⁻¹

theorem mem_below {p : ℕ} {x : ℝ} : p ∈ below x ↔ (p:ℝ) < x ∧ p.Prime := by
  rw [below, Nat.mem_primesBelow,Nat.lt_ceil]
theorem below_mono : Monotone below := fun _ _ h _ hp =>
  mem_below.mpr ⟨(mem_below.mp hp).1.trans_le h,(mem_below.mp hp).2⟩
theorem prime_gt {p : ℕ} (hp : p.Prime) : 1 < (p:ℝ) := by exact_mod_cast hp.one_lt
theorem factor_gt {p : ℕ} (hp : p.Prime) : 1 < factor p := by
  rw [factor,lt_div_iff₀ (sub_pos.mpr (prime_gt hp))]
  linarith
theorem T_pos (x : ℝ) : 0 < T x :=
  mul_pos (inv_pos.mpr eg_pos)
    (prod_pos fun _ hp => zero_lt_one.trans (factor_gt (mem_below.mp hp).2))
theorem T_mono : Monotone T := by
  intro x y h
  apply mul_le_mul_of_nonneg_left _ (inv_pos.mpr eg_pos).le
  exact prod_le_prod_of_subset_of_one_le (below_mono h)
    (fun _ hp => zero_le_one.trans (factor_gt (mem_below.mp hp).2).le)
    (fun _ h _ => (factor_gt (mem_below.mp h).2).le)
theorem right_gt {p : ℕ} (hp : p.Prime) : T p < right p :=
  lt_mul_of_one_lt_right (T_pos _) (factor_gt hp)

lemma mem_primesLE_real {p : ℕ} {x : ℝ} (hx : 0 ≤ x) :
    p ∈ Nat.primesLE ⌊x⌋₊ ↔ (p:ℝ) ≤ x ∧ p.Prime := by
  rw [Nat.mem_primesLE,Nat.le_floor_iff hx]

theorem closed_prime {p : ℕ} (hp : p.Prime) : closedT p = right p := by
  have he : Nat.primesLE ⌊(p:ℝ)⌋₊ = insert p (below p) := by
    ext q
    rw [mem_primesLE_real (by positivity), mem_insert,mem_below,Nat.cast_le,Nat.cast_lt]
    rw [le_iff_lt_or_eq]
    by_cases h : q = p
    · simp [h,hp]
    · simp [h]
  have hn : p ∉ below (p:ℝ) := by simp [mem_below]
  rw [closedT, he, prod_insert hn, right, T]
  ring

theorem right_le_T {p : ℕ} (hp : p.Prime) {x : ℝ} (h : (p:ℝ) < x) :
    right p ≤ T x := by
  have hs : Nat.primesLE ⌊(p:ℝ)⌋₊ ⊆ below x := by
    intro q hq
    obtain ⟨hl,hp'⟩ := (mem_primesLE_real (by positivity : 0 ≤ (p:ℝ))).mp hq
    exact mem_below.mpr ⟨hl.trans_lt h,hp'⟩
  rw [← closed_prime hp,closedT,T]
  exact mul_le_mul_of_nonneg_left (prod_le_prod_of_subset_of_one_le hs
    (fun _ hq => zero_le_one.trans (factor_gt (Nat.mem_primesLE.mp hq).2).le)
    (fun _ hq _ => (factor_gt (mem_below.mp hq).2).le)) (inv_pos.mpr eg_pos).le

theorem right_diff {p : ℕ} (hp : p.Prime) :
    right p - T p = T p / ((p:ℝ)-1) := by
  have hd := sub_pos.mpr (prime_gt hp)
  rw [right,factor]
  field_simp
  ring

lemma next_cell {p : ℕ} (hp : p.Prime) : T ((p:ℝ)+1) = right p := by
  rw [← closed_prime hp,closedT,T]
  have hs : below ((p:ℝ)+1) = Nat.primesLE ⌊(p:ℝ)⌋₊ := by
    ext q
    rw [mem_below,mem_primesLE_real (by positivity)]
    exact and_congr_left' (by exact_mod_cast (Nat.lt_succ_iff (m:=q) (n:=p)))
  rw [hs]

theorem telescope {p : ℕ} (hp : p.Prime) : V p / p =
    eg⁻¹ * ((T p)⁻¹ - (right p)⁻¹) := by
  have hp₁ := sub_pos.mpr (prime_gt hp)
  have hp₀ := zero_lt_one.trans (prime_gt hp)
  have ht := T_pos p
  have hg := eg_pos
  rw [V,right,factor]
  field_simp
  ring

end Ptwo
