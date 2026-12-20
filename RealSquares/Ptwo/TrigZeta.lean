import Ptwo.Defs
import Mathlib.Analysis.PSeries

/-! The two elementary convergent series used below. Index zero contributes
zero, a convenient convention for the arithmetic decompositions. -/
noncomputable section
open Filter Finset
open scoped BigOperators Topology
namespace Ptwo.Trig

def zeta (p : ℕ) : ℝ := ∑' n : ℕ, 1/(n:ℝ)^p

lemma zeta_nonneg (p : ℕ) : 0 ≤ zeta p := tsum_nonneg fun _ ↦ by positivity

lemma summable_cube : Summable (fun n : ℕ ↦ 1/(n:ℝ)^3) :=
  Real.summable_one_div_nat_pow.mpr (by norm_num)

lemma summable_square : Summable (fun n : ℕ ↦ 1/(n:ℝ)^2) :=
  Real.summable_one_div_nat_pow.mpr (by norm_num)

lemma zeta_two : zeta 2 ≤ 2 := by
  have hi : ∀ n : ℕ, 1 ≤ n →
      (∑ i ∈ range (n+1), 1/(i:ℝ)^2) + 1/(n:ℝ) ≤ 2 := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => norm_num [sum_range_succ]
    | succ n hn ih =>
      have h : 0 < (n:ℝ) := by exact_mod_cast hn
      have hle : 1 / ((n:ℝ)+1)^2 + 1/((n:ℝ)+1) ≤ 1/(n:ℝ) := by
        field_simp
        nlinarith
      rw [sum_range_succ, Nat.cast_add_one]
      linarith
  apply le_of_tendsto summable_square.hasSum.tendsto_sum_nat
  filter_upwards [eventually_ge_atTop 2] with n hn
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  exact le_trans (le_add_of_nonneg_right (by positivity)) (hi m (by omega))

lemma zeta_three : zeta 3 ≤ 1.203 := by
  have hi : ∀ n : ℕ, 10 ≤ n →
      (∑ i ∈ range (n+1), 1/(i:ℝ)^3) + 1/(2*(n:ℝ)^2) ≤ 1.203 := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => norm_num [sum_range_succ]
    | succ n hn ih =>
      have h : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
      have hle : 1 / ((n:ℝ)+1)^3 + 1/(2*((n:ℝ)+1)^2) ≤ 1/(2*(n:ℝ)^2) := by
        field_simp
        nlinarith
      rw [sum_range_succ, Nat.cast_add_one]
      linarith
  apply le_of_tendsto summable_cube.hasSum.tendsto_sum_nat
  filter_upwards [eventually_ge_atTop 11] with n hn
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  exact le_trans (le_add_of_nonneg_right (by positivity)) (hi m (by omega))

end Ptwo.Trig
