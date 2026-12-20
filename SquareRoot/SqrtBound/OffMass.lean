import SqrtBound.MeanDefs
import SqrtBound.MaskMult

/-!
# Two bounds for the mass of the multiplicities

The square bound counts all pairs of numerators once. For a short
difference interval the pointwise multiplicity bound gives a second
estimate which avoids paying H² for the M/F term of the transform.
-/

noncomputable section
open Finset
namespace RootSieve
namespace Off

theorem weight_pair_le (H r s : ℕ) (I : Finset ℕ) :
    ∑ k ∈ I, (mult H r s k : ℝ) ≤ (H:ℝ)^2 := by
  let A := (Icc 1 H) ×ˢ (Icc 1 H)
  let g (u : ℕ × ℕ) := u.1*s - u.2*r
  have h : ∑ k ∈ I, mult H r s k ≤ H^2 := by
    calc
      _ ≤ ∑ k ∈ I, (A.filter fun u => g u = k).card := by
        refine sum_le_sum fun k _ => card_le_card fun u hu => ?_
        obtain ⟨ha, he⟩ := mem_filter.mp hu
        exact mem_filter.mpr ⟨ha, by unfold g; rw [he, Nat.add_sub_cancel_left]⟩
      _ ≤ A.card := by rw [sum_card_fiberwise_eq_card_filter]; exact card_filter_le _ _
      _ = H^2 := by simp [A, card_product, Nat.card_Icc, sq]
  exact_mod_cast h

def mass (s : Frame) (A : Finset Triple) (I : Finset ℕ) :=
  ∑ u ∈ A, ∑ k ∈ I, (mult s.H u.2.1 u.2.2 k : ℝ)

variable (s : Frame) {A : Finset Triple} {I : Finset ℕ}

theorem mass_nonneg (A : Finset Triple) (I : Finset ℕ) : 0 ≤ mass s A I :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => Nat.cast_nonneg _

theorem mass_pair (hA : s.Good A) (I : Finset ℕ) :
    mass s A I ≤ 16*s.C * s.H₀^2 := by
  calc
    _ ≤ ∑ _ ∈ A, (s.H:ℝ)^2 := sum_le_sum fun u _ => weight_pair_le _ _ _ _
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      have := s.Cpos
      exact mul_le_mul (s.card_triples hA)
        (pow_le_pow_left₀ (Nat.cast_nonneg _) s.Hle 2) (sq_nonneg _) (by positivity)

theorem weight_interval_le {u : Triple} (hu : valid s.N s.D u)
    (hi : I ⊆ Icc s.K (4*s.K)) :
    ∑ k ∈ I, (mult s.H u.2.1 u.2.2 k : ℝ) ≤ 20 * s.K * s.W := by
  have hr := (s.pos_triple hu).2.1
  calc
    _ ≤ ∑ _ ∈ I, 5*s.W :=
      sum_le_sum fun k _ =>
        (mult_le s.H _ _ k hr hu.2.2.2.2).trans (s.h_r hu)
    _ ≤ 4*s.K * (5*s.W) := by
      rw [sum_const, nsmul_eq_mul]
      have := s.Wpos
      exact mul_le_mul_of_nonneg_right (card_I_le s.K1 hi) (by positivity)
    _ = _ := by ring

theorem mass_interval (hA : s.Good A) (hi : I ⊆ Icc s.K (4*s.K)) :
    mass s A I ≤ 16*s.C * (20*s.K*s.W) := by
  calc
    _ ≤ ∑ _ ∈ A, 20*s.K*s.W := sum_le_sum fun _ hu => weight_interval_le s (hA _ hu) hi
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      have := s.Wpos
      exact mul_le_mul_of_nonneg_right (s.card_triples hA) (by positivity)

theorem trivial_rootMean (hA : s.Good A) (I : Finset ℕ) {a : ℕ → ℂ} (ha : UnitCoeffs a) :
    rootMean s.H s.x s.L A I a ≤ 16*s.C * (128*s.L) * s.H₀^2 := by
  calc
    _ ≤ ∑ _ ∈ A ×ˢ dual s.L, (s.H:ℝ)^2 := by
      refine sum_le_sum fun j _ => ?_
      refine le_trans ?_ (weight_pair_le s.H j.1.2.1 j.1.2.2 I)
      refine norm_sum_le_of_le _ fun k _ => ?_
      rw [twistRoot, norm_mul, norm_mul, norm_wave, mul_one, Complex.norm_natCast]
      exact mul_le_of_le_one_right (Nat.cast_nonneg _) (ha k)
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul, card_product, Nat.cast_mul]
      have hC := s.Cpos
      have hL := s.Lpos
      exact mul_le_mul (mul_le_mul (s.card_triples hA) (dual_card hL.le)
        (Nat.cast_nonneg _) (by positivity)) (pow_le_pow_left₀ (Nat.cast_nonneg _) s.Hle 2)
        (sq_nonneg _) (by positivity)

end Off
end RootSieve
