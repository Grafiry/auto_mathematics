import SqrtBound.MaskSpectrum
import SqrtBound.MaskMult

/-!
# Section 5: restricted shifts with exact sieve multiplicities

The discrete period r(4H+4K+1) works uniformly on the entire required
range. All estimates are explicit. The final constant is 16875.
-/

noncomputable section
open Finset
open scoped ComplexConjugate
namespace RootSieve
namespace Mask

variable {H K r s : ℕ}

private theorem budget_ok (hr : 1 ≤ r) (H K s : ℕ) :
    let N := 4*H+4*K+1
    (((r*N : ℕ):ℝ))⁻¹ *
        (((H:ℝ) + 2*r*(1 + Real.log r)) * ((H:ℝ) + 2*N*(1 + Real.log N))) ≤
      budget H K r s := by
  intro N
  let Y := 2 + H + K + r + (s : ℝ)
  let L := 1 + Real.log Y
  have hr₁ : 1 ≤ (r:ℝ) := by exact_mod_cast hr
  have hNr : (N:ℝ) = 4*H + 4*K + 1 := by unfold N; push_cast; rfl
  have hN₁ : 1 ≤ (N:ℝ) := by rw [hNr]; simp; positivity
  have hY : 1 ≤ Y := by unfold Y; linarith
  have hY₂ : (N:ℝ) ≤ Y^2 := by
    rw [hNr]
    unfold Y
    nlinarith only [sq_nonneg ((H:ℝ)+K+r+s), Nat.cast_nonneg (α:=ℝ) r,
      Nat.cast_nonneg (α:=ℝ) s]
  have hL : 1 ≤ L := le_add_of_nonneg_right (Real.log_nonneg hY)
  have hrL : 1 + Real.log r ≤ L :=
    add_le_add_right (Real.log_le_log (by positivity) (by unfold Y; linarith)) _
  have hNL : 1 + Real.log N ≤ 2*L := by
    have h := Real.log_le_log (zero_lt_one.trans_le hN₁) hY₂
    rw [Real.log_pow, Nat.cast_ofNat] at h
    unfold L
    linarith
  have h₁ : (H:ℝ) + 2*r*(1 + Real.log r) ≤ 3*(r+H)*L := by
    nlinarith only [mul_le_mul_of_nonneg_left hrL (Nat.cast_nonneg (α:=ℝ) r),
      mul_le_mul_of_nonneg_left hL (Nat.cast_nonneg (α:=ℝ) H),
      mul_le_mul_of_nonneg_left hL (Nat.cast_nonneg (α:=ℝ) r),
      Nat.cast_nonneg (α:=ℝ) H, hr₁]
  have h₂ : (H:ℝ) + 2*N*(1 + Real.log N) ≤ 5*N*L := by
    have hH : (H:ℝ) ≤ N := by rw [hNr]; linarith
    nlinarith only [mul_le_mul_of_nonneg_left hNL (Nat.cast_nonneg (α:=ℝ) N),
      mul_le_mul_of_nonneg_left hL (Nat.cast_nonneg (α:=ℝ) N), hH]
  have hp : 0 ≤ Real.log N := Real.log_nonneg hN₁
  have hNpos : 0 < (N:ℝ) := zero_lt_one.trans_le hN₁
  calc
    _ ≤ (((r*N : ℕ):ℝ))⁻¹ * ((3*(r+H)*L) * (5*N*L)) := by
      have hLp := zero_lt_one.trans_le hL
      gcongr
    _ = 15 * L^2 * (1+(H:ℝ)/r) := by
      rw [Nat.cast_mul]
      field_simp
      ring
    _ = _ := rfl

theorem expansion_exists (hr : 1 ≤ r) (hsr : s ≤ 4*r) (hs : Nat.Coprime r s)
    (H K : ℕ) : Nonempty (Expansion H K r s) := by
  let N := 4*H+4*K+1
  have hN : 0 < N := by unfold N; omega
  have hp : (r*N : ℂ) ≠ 0 := by exact_mod_cast (Nat.mul_pos hr hN).ne'
  refine ⟨⟨range (r*N), fun j => ((r*N : ℕ):ℂ)⁻¹ * raw H r s (node (r*N) ^ j),
    fun j => conj (node (r*N) ^ j), fun j _ => by simp [node_norm], ?_, ?_⟩⟩
  · simp only [norm_mul, norm_inv, Complex.norm_natCast, ← mul_sum]
    refine (mul_le_mul_of_nonneg_left (raw_mass hr hN hs H) (by positivity)).trans ?_
    exact budget_ok hr H K s
  · intro k hk
    have hx : H*s < r*N := by
      unfold N
      nlinarith [Nat.mul_le_mul_left H hsr]
    have hy : H*r+k < r*N := by
      unfold N
      nlinarith [Nat.mul_le_mul_right K hr]
    simp only [mul_assoc, ← mul_sum]
    rw [raw_identity hx hy, Nat.cast_mul, mul_comm (mult H r s k : ℂ), inv_mul_cancel_left₀ hp]

end Mask

theorem shiftBound : ShiftBound := by
  refine ⟨16875, by norm_num, ?_⟩
  intro H K Q r s hH hQ hQK hr hrK _ hsr hs I hI f hf
  obtain ⟨E⟩ := Mask.expansion_exists hr hsr hs H K
  exact Mask.of_expansion E hH hQ hQK hr hrK hs hI hf

end RootSieve
