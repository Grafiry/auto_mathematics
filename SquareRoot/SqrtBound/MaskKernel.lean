import SqrtBound.MaskRoots
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# A uniform finite Dirichlet kernel bound

Rotate a grid to put a nearest sample first. The triangle inequality
loses at most a factor of two in the chord lower bound. The remaining
reciprocal distances sum to at most two harmonic sums.
-/

noncomputable section
open Finset
namespace RootSieve.Mask

def kernel (H : ℕ) (z : ℂ) := ∑ h ∈ Icc 1 H, z^h

theorem kernel_le {z : ℂ} (hz : ‖z‖ = 1) (H : ℕ) : ‖kernel H z‖ ≤ (H:ℝ) := by
  unfold kernel
  refine (norm_sum_le _ _).trans_eq ?_
  simp [norm_pow, hz, Nat.card_Icc]

theorem kernel_mul {z : ℂ} (hz : ‖z‖ = 1) (H : ℕ) :
    ‖kernel H z‖ * ‖z-1‖ ≤ 2 := by
  rw [← norm_mul, kernel, ← Ico_add_one_right_eq_Icc, geom_sum_Ico_mul z (by omega)]
  refine (norm_sub_le _ _).trans_eq ?_
  simp [norm_pow, hz]
  norm_num

private theorem nearest_bound {u : ℂ} (hu : ‖u‖ = 1) {N j : ℕ} (hj : 0 < j)
    (hjN : j < N) (hnear : ‖u-1‖ ≤ ‖u * node N ^ j - 1‖) (H : ℕ) :
    ‖kernel H (u * node N ^ j)‖ ≤ (N:ℝ) / min j (N-j) := by
  have hN := hj.trans hjN
  have hw : ‖u * node N ^ j‖ = 1 := by simp [norm_pow, node_norm, hu]
  have hd : 4 * (min j (N-j) : ℕ) / (N:ℝ) ≤ 2 * ‖u * node N ^ j - 1‖ := by
    calc
      _ ≤ ‖node N ^ j - 1‖ := node_chord hN hjN.le
      _ = ‖u * node N ^ j - u‖ := by rw [← mul_sub_one, norm_mul, hu, one_mul]
      _ ≤ ‖u * node N ^ j - 1‖ + ‖1 - u‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ _ := by rw [norm_sub_rev (1:ℂ)]; linarith
  have hd' := mul_le_mul_of_nonneg_left hd (norm_nonneg (kernel H (u * node N ^ j)))
  have hmin : 0 < min j (N-j) := by omega
  have hNr : 0 < (N:ℝ) := by positivity
  rw [← mul_div_assoc, div_le_iff₀ hNr] at hd'
  rw [le_div_iff₀ (by positivity)]
  nlinarith only [hd', mul_le_mul_of_nonneg_right (kernel_mul hw H) hNr.le]

private theorem reciprocal_sum (N : ℕ) :
    ∑ j ∈ (range N).erase 0, ((min j (N-j) : ℕ):ℝ)⁻¹ ≤ 2*(1 + Real.log N) := by
  let A := (range N).erase 0
  have mem : ∀ j ∈ A, 1 ≤ j ∧ j < N := by
    intro j hj
    obtain ⟨h, h'⟩ := mem_erase.mp hj
    exact ⟨Nat.one_le_iff_ne_zero.mpr h, mem_range.mp h'⟩
  have hsum : ∑ j ∈ A, (j:ℝ)⁻¹ ≤ 1 + Real.log N := by
    have sub : A ⊆ Icc 1 N := fun j hj => mem_Icc.mpr ⟨(mem j hj).1, (mem j hj).2.le⟩
    refine (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)).trans ?_
    simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] using
      harmonic_le_one_add_log N
  have hperm : ∑ j ∈ A, ((N-j : ℕ):ℝ)⁻¹ = ∑ j ∈ A, (j:ℝ)⁻¹ := by
    have hm : ∀ j ∈ A, N-j ∈ A := by
      intro j hj
      obtain ⟨h₀, h₁⟩ := mem j hj
      exact mem_erase.mpr ⟨by omega, mem_range.mpr (by omega)⟩
    refine sum_bij' (fun j _ => N-j) (fun j _ => N-j) hm hm ?_ ?_ (fun _ _ => rfl)
    · exact fun j hj => Nat.sub_sub_self (mem j hj).2.le
    · exact fun j hj => Nat.sub_sub_self (mem j hj).2.le
  calc
    _ ≤ ∑ j ∈ A, ((j:ℝ)⁻¹ + ((N-j : ℕ):ℝ)⁻¹) := by
      refine sum_le_sum fun j _ => ?_
      rcases le_total j (N-j) with h|h
      · rw [min_eq_left h]
        exact le_add_of_nonneg_right (by positivity)
      · rw [min_eq_right h]
        exact le_add_of_nonneg_left (by positivity)
    _ ≤ _ := by rw [sum_add_distrib, hperm, two_mul]; exact add_le_add hsum hsum

theorem kernel_grid {N : ℕ} (hN : 0 < N) {u : ℂ} (hu : ‖u‖ = 1) (H : ℕ) :
    ∑ j ∈ range N, ‖kernel H (u * node N ^ j)‖ ≤ (H:ℝ) + 2*N*(1 + Real.log N) := by
  obtain ⟨m, _, hm⟩ := exists_min_image (range N) (fun j => ‖u * node N ^ j - 1‖)
    ⟨0, mem_range.mpr hN⟩
  let w := u * node N ^ m
  have hw : ‖w‖ = 1 := by simp [w, hu, norm_pow, node_norm]
  have hn : ∀ j, ‖w-1‖ ≤ ‖w * node N ^ j - 1‖ := by
    intro j
    have h := hm ((m+j)%N) (mem_range.mpr (Nat.mod_lt _ hN))
    simpa only [w, node_mod hN, pow_add, mul_assoc] using h
  have hshift : ∑ j ∈ range N, ‖kernel H (w * node N ^ j)‖ =
      ∑ j ∈ range N, ‖kernel H (u * node N ^ j)‖ := by
    simpa only [w, pow_add, mul_assoc] using sum_node_perm hN (m + ·)
      (fun _ _ e => (Nat.ModEq.refl m).add_left_cancel e) (fun z => ‖kernel H (u * z)‖)
  rw [← hshift, ← sum_erase_add _ _ (mem_range.mpr hN), pow_zero, mul_one, add_comm]
  refine add_le_add (kernel_le hw _) ?_
  calc
    _ ≤ ∑ j ∈ (range N).erase 0, (N:ℝ) * ((min j (N-j) : ℕ):ℝ)⁻¹ := by
      refine sum_le_sum fun j hj => ?_
      obtain ⟨hj₀, hj₁⟩ := mem_erase.mp hj
      rw [← div_eq_mul_inv]
      exact nearest_bound hw (Nat.pos_of_ne_zero hj₀) (mem_range.mp hj₁) (hn j) _
    _ ≤ _ := by
      rw [← mul_sum, mul_comm 2, mul_assoc]
      exact mul_le_mul_of_nonneg_left (reciprocal_sum N) (by positivity)

end RootSieve.Mask
