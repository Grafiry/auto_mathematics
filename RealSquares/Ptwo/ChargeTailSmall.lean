import Ptwo.ChargeFactors
import Mathlib.Tactic.FieldSimp

/-!
# Square-divisibility tail up to the splitting point

For a fixed modulus use the distinct quotients of its multiples in the
open interval. A telescoping reciprocal difference bounds the sum of
their densities, including a nonintegral lower cutoff.
-/

noncomputable section
open Finset
namespace Ptwo.Charge

variable {x Z Y : ℝ} {d p : ℕ}

theorem H_pos (hx : 1 ≤ x) : 0 < H x := by unfold H; linarith

theorem multiples_card (hx : 1 ≤ x) (hd : 1 ≤ d) :
    (((band x).filter fun m => d ∣ m).card : ℝ) ≤ 2*H x / d + 1 := by
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  let a := x^2/d
  let b := (x+1)^2/d
  have hab : a ≤ b := div_le_div_of_nonneg_right (by nlinarith) hd'.le
  have hA : 0 ≤ a := by unfold a; positivity
  have hB : 0 ≤ b := hA.trans hab
  have hcard : ((band x).filter fun m => d ∣ m).card ≤
      (Icc (⌊a⌋₊ + 1) ⌊b⌋₊).card := by
    apply card_le_card_of_injOn (· / d)
    · intro m hm
      obtain ⟨hm', hdm⟩ := mem_filter.mp hm
      obtain ⟨hl,hu⟩ := (mem_filter.mp hm').2
      have e : ((m/d : ℕ):ℝ)*d = m := by exact_mod_cast Nat.div_mul_cancel hdm
      have hl' : a < ((m/d : ℕ):ℝ) := (div_lt_iff₀ hd').mpr (by rwa [e])
      have hu' : ((m/d : ℕ):ℝ) ≤ b := (le_div_iff₀ hd').mpr (by rw [e]; exact hu.le)
      exact mem_Icc.mpr ⟨(Nat.floor_lt hA).mpr hl', Nat.le_floor hu'⟩
    · intro m hm n hn he
      exact (Nat.div_mul_cancel (mem_filter.mp hm).2).symm.trans
        ((congrArg (· * d) he).trans (Nat.div_mul_cancel (mem_filter.mp hn).2))
  have hc : ⌊a⌋₊ + 1 ≤ ⌊b⌋₊ + 1 := Nat.add_le_add_right (Nat.floor_mono hab) 1
  refine (Nat.cast_le.mpr hcard).trans ?_
  rw [Nat.card_Icc, Nat.cast_sub hc]
  push_cast
  have he : b-a = 2*H x/d := by unfold a b H; ring
  linarith only [Nat.lt_floor_add_one a, Nat.floor_le hB, he]

private theorem reciprocal_step {r : ℝ} (hr : 1 < r) :
    1/r^2 ≤ -(1/r) - -(1/(r-1)) := by
  have h : 0 < r := zero_lt_one.trans hr
  have h' : 0 < r-1 := sub_pos.mpr hr
  field_simp
  linarith

theorem reciprocal_tail (hz : 1 < Z) (n : ℕ) :
    ∑ p ∈ Icc ⌈Z⌉₊ n, 1/(p:ℝ)^2 ≤ 1/(Z-1) := by
  have hz' : 0 < Z-1 := sub_pos.mpr hz
  by_cases hi : ⌈Z⌉₊ ≤ n
  · let f (k : ℕ) : ℝ := -(1 / ((k:ℝ)-1))
    calc
      _ ≤ ∑ p ∈ Icc ⌈Z⌉₊ n, (f (p+1) - f p) := by
        refine sum_le_sum fun p hp => ?_
        have hp' : 1 < (p:ℝ) :=
          hz.trans_le ((Nat.le_ceil Z).trans (Nat.cast_le.mpr (mem_Icc.mp hp).1))
        simpa only [f, Nat.cast_add, Nat.cast_one, add_sub_cancel_right] using reciprocal_step hp'
      _ = f (n+1) - f ⌈Z⌉₊ := sum_Icc_sub hi _
      _ ≤ _ := by
        have h₀ : f (n+1) ≤ 0 := by
          unfold f
          rw [Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
          exact neg_nonpos.mpr (by positivity)
        have h₁ := one_div_le_one_div_of_le hz' (sub_le_sub_right (Nat.le_ceil Z) 1)
        unfold f at *
        linarith
  · rw [Icc_eq_empty hi, sum_empty]
    positivity

def lowSquares (x Z Y : ℝ) : Finset ℕ :=
  (Icc ⌈Z⌉₊ ⌊Y⌋₊).biUnion fun p => (band x).filter fun m => p^2 ∣ m

theorem low_card (hx : 1 ≤ x) (hz : 1 < Z) (hy : 0 ≤ Y) :
    ((lowSquares x Z Y).card : ℝ) ≤ 2*H x/(Z-1) + Y := by
  have hH := H_pos hx
  unfold lowSquares
  refine (Nat.cast_le.mpr card_biUnion_le).trans ?_
  rw [Nat.cast_sum]
  have hceil : 1 < (⌈Z⌉₊:ℝ) := hz.trans_le (Nat.le_ceil Z)
  have hceil' : 1 < ⌈Z⌉₊ := by exact_mod_cast hceil
  calc
    _ ≤ ∑ p ∈ Icc ⌈Z⌉₊ ⌊Y⌋₊, (2*H x * (1/(p:ℝ)^2) + 1) := by
      refine sum_le_sum fun p hp => ?_
      have hp' := hceil'.le.trans (mem_Icc.mp hp).1
      have h := multiples_card hx (show 1 ≤ p^2 by exact Nat.one_le_pow _ _ hp')
      rw [Nat.cast_pow] at h
      exact h.trans_eq (by ring)
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, mul_one]
      apply add_le_add
      · exact (mul_le_mul_of_nonneg_left (reciprocal_tail hz _) (by positivity :
          0 ≤ 2*H x)).trans_eq (by ring)
      · rw [Nat.card_Icc]
        exact (Nat.cast_le.mpr (show ⌊Y⌋₊+1-⌈Z⌉₊ ≤ ⌊Y⌋₊ by omega)).trans (Nat.floor_le hy)

end Ptwo.Charge
