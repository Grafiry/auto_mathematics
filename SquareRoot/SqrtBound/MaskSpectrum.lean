import SqrtBound.MaskKernel
import SqrtBound.MaskWeighted

/-!
# A finite Fourier representation of the exact multiplicity

The period is r times N, with N chosen so that neither side of the
defining equality can wrap around. Grouping its frequencies as a+Nb
makes the second kernel independent of b. Coprimality turns the first
kernel into an equally spaced, translated r-point grid.
-/

noncomputable section
open Finset
open scoped ComplexConjugate
namespace RootSieve.Mask

variable {H K N r s : ℕ}

def raw (H r s : ℕ) (z : ℂ) : ℂ := kernel H (z^s) * conj (kernel H (z^r))

theorem raw_expand (H r s k : ℕ) (z : ℂ) :
    raw H r s z * (conj z)^k =
      ∑ u ∈ (Icc 1 H) ×ˢ (Icc 1 H), z^(u.1*s) * conj (z^(u.2*r+k)) := by
  simp only [raw, kernel, map_sum, mul_sum, sum_mul, sum_product]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  rw [← pow_mul, ← pow_mul, pow_add, map_mul, map_pow _ _ k, Nat.mul_comm x s, Nat.mul_comm y r,
    mul_assoc]

theorem raw_identity {k : ℕ} (hx : H*s < N) (hy : H*r + k < N) :
    ∑ j ∈ range N, raw H r s (node N ^ j) * (conj (node N ^ j))^k =
      (mult H r s k : ℂ) * N := by
  simp only [raw_expand]
  rw [sum_comm, mult, card_filter, Nat.cast_sum, sum_mul]
  refine sum_congr rfl fun u hu => ?_
  obtain ⟨hu₁, hu₂⟩ := mem_product.mp hu
  have h₁ := (Nat.mul_le_mul_right s (mem_Icc.mp hu₁).2).trans_lt hx
  have h₂ := (Nat.add_le_add_right (Nat.mul_le_mul_right r (mem_Icc.mp hu₂).2) k).trans_lt hy
  rw [node_delta h₁ h₂]
  split <;> simp

private theorem sum_period (N r : ℕ) (g : ℕ → ℝ) :
    ∑ j ∈ range (r*N), g j = ∑ a ∈ range N, ∑ b ∈ range r, g (a + N*b) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Nat.succ_mul, sum_range_add, ih]
    simp only [sum_range_succ, sum_add_distrib]
    rw [Nat.mul_comm N r]
    exact congrArg (_ + ·) (sum_congr rfl fun a _ => congrArg g (Nat.add_comm _ _))

theorem raw_split (hr : 0 < r) (hN : 0 < N) (H s a b : ℕ) :
    ‖raw H r s (node (r*N) ^ (a + N*b))‖ =
      ‖kernel H ((node (r*N)^a)^s * node r ^ (b*s))‖ * ‖kernel H (node N ^ a)‖ := by
  rw [raw, norm_mul, Complex.norm_conj, pow_add, pow_mul, node_scale hr hN, mul_pow,
    ← pow_mul (node r), mul_pow, ← pow_mul _ a r, Nat.mul_comm a r, pow_mul _ r a,
    show node (r*N)^r = node N by rw [Nat.mul_comm r N, node_scale hN hr],
    ← pow_mul _ b r, Nat.mul_comm b r, pow_mul _ r b, node_order hr, one_pow, mul_one]

theorem raw_mass (hr : 0 < r) (hN : 0 < N) (hs : Nat.Coprime r s) (H : ℕ) :
    ∑ j ∈ range (r*N), ‖raw H r s (node (r*N) ^ j)‖ ≤
      ((H:ℝ) + 2*r*(1 + Real.log r)) * ((H:ℝ) + 2*N*(1 + Real.log N)) := by
  have hr₀ : 1 ≤ (r:ℝ) := by exact_mod_cast hr
  have hr₁ := Real.log_nonneg hr₀
  rw [sum_period]
  calc
    _ ≤ ∑ a ∈ range N, ((H:ℝ) + 2*r*(1 + Real.log r)) * ‖kernel H (node N ^ a)‖ := by
      refine sum_le_sum fun a _ => ?_
      simp only [raw_split hr hN, ← sum_mul]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      have hu : ‖(node (r*N)^a)^s‖ = 1 := by simp [node_norm]
      rw [sum_node_perm hr (· * s) (fun _ _ e => e.cancel_right_of_coprime hs)
        (fun z => ‖kernel H ((node (r*N)^a)^s * z)‖)]
      exact kernel_grid hr hu H
    _ ≤ _ := by
      rw [← mul_sum]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      simpa using kernel_grid hN (norm_one (α:=ℂ)) H

end RootSieve.Mask
