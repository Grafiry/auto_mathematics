import SqrtBound.BlockDefs
import SqrtBound.Divisors
import Mathlib.Data.Nat.Log

/-!
# Dyadic partitions with a widened final interval

The dyadic base is computed after capping the index at R. For the
uncapped part the boxes are the usual half-open intervals [D,2D).
Indices up to 2R+1 are covered by allowing the last box to extend to
4D. All bases divide the greatest power of two at most R.
-/

noncomputable section
open Finset
namespace RootSieve.Reduce

def bands (R : ℕ) : Finset ℕ := (range (Nat.log 2 R + 1)).image (fun i => 2^i)

def base (R n : ℕ) : ℕ := 2^(Nat.log 2 (min n R))

theorem base_mem (R n : ℕ) : base R n ∈ bands R := by
  exact mem_image.mpr ⟨Nat.log 2 (min n R), mem_range.mpr
    (Nat.lt_succ_of_le (Nat.log_mono_right (min_le_right n R))), rfl⟩

theorem mem_bands {R D : ℕ} (hR : 1 ≤ R) (hD : D ∈ bands R) : 1 ≤ D ∧ D ≤ R := by
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hD
  exact ⟨Nat.one_le_pow _ _ (by decide), Nat.pow_le_of_le_log
    (Nat.ne_of_gt hR) (Nat.lt_succ_iff.mp (mem_range.mp hi))⟩

theorem base_eq_iff {R n D : ℕ} (hn : 1 ≤ n) (hnR : n ≤ R) (hD : D ∈ bands R) :
    base R n = D ↔ n ∈ box D := by
  rw [base, min_eq_left hnR, box, mem_Ico]
  constructor
  · rintro rfl
    refine ⟨Nat.pow_log_le_self 2 (Nat.ne_of_gt hn), ?_⟩
    simpa only [pow_succ', Nat.succ_eq_add_one] using Nat.lt_pow_succ_log_self
      (by decide : 1 < (2:ℕ)) n
  · obtain ⟨i, _, rfl⟩ := mem_image.mp hD
    rintro ⟨hl, hu⟩
    rw [Nat.log_eq_of_pow_le_of_lt_pow hl (by rw [pow_succ']; exact hu)]

theorem base_range {R n : ℕ} (hR : 1 ≤ R) (hn : 1 ≤ n) (hnR : n ≤ 2*R+1) :
    base R n ≤ n ∧ n < 4 * base R n := by
  have h := Nat.lt_pow_succ_log_self (by decide : 1 < (2:ℕ)) (min n R)
  rw [pow_succ'] at h
  change min n R < 2 * base R n at h
  refine ⟨(Nat.pow_log_le_self 2 (show min n R ≠ 0 by omega)).trans (min_le_left n R), ?_⟩
  omega

theorem card_bands {R : ℕ} {T Y : ℝ} (hR : 1 ≤ R) (hRT : (R : ℝ) ≤ T^8)
    (hb : DivBudget T Y) : ((bands R).card : ℝ) ≤ Y := by
  have hpos : (2:ℕ)^Nat.log 2 R ≠ 0 := by positivity
  have hsub : bands R ⊆ ((2:ℕ)^Nat.log 2 R).divisors := by
    intro d hd
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hd
    exact Nat.mem_divisors.mpr
      ⟨Nat.pow_dvd_pow 2 (Nat.lt_succ_iff.mp (mem_range.mp hi)), hpos⟩
  exact (Nat.cast_le.mpr (card_le_card hsub)).trans (hb _ hpos
    ((Nat.cast_le.mpr (Nat.pow_log_le_self 2 (Nat.ne_of_gt hR))).trans hRT))

theorem sum_bands {α β : Type*} [AddCommMonoid β] (R : ℕ) (A : Finset α)
    (idx : α → ℕ) (g : α → β) :
    ∑ d ∈ bands R, ∑ a ∈ A with base R (idx a) = d, g a = ∑ a ∈ A, g a :=
  sum_fiberwise_of_maps_to (g := fun a => base R (idx a)) (fun _ _ => base_mem _ _) g

end RootSieve.Reduce
