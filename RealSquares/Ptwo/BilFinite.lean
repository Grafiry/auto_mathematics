import Ptwo.BilCross

/-! Estimates independent of the numerator cutoff. -/
noncomputable section
open Real Finset
open scoped BigOperators
namespace Ptwo.Bil
open Trig

def bval (S : Finset ℕ) (y : ℕ → ℝ) (i : Freq) := coeff S y i.1
def energyFactor (x P R : ℝ) := R^2/(H x/P)

variable {x P R K : ℝ} {S : Finset ℕ}

lemma size_eq (x P : ℝ) (k n : ℕ) : size x P (k,n) = (H x/P/k)*n := by
  simp only [size,ratio]
  ring

lemma all_freq_le (S : Finset ℕ) (N : ℕ) (f : Freq → ℝ) (h : ∀ i, 0 ≤ f i) :
    (∑ i ∈ frequencies S N, f i) ≤ ∑ k ∈ keys S, ∑ n ∈ Icc 1 N, f (k,n) := by
  rw [← sum_product]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ ↦ h _)

private lemma moment_sum (hx : 1 ≤ x) (hp : 0 < P) (hr : 0 < R) (hS : Support S R)
    (y : ℕ → ℝ) (N : ℕ) (F : ℝ → ℝ) {C : ℝ}
    (hC : 0 ≤ C) (hf : ∀ s, 0 ≤ F s)
    (hb : ∀ t : ℝ, 0 < t → (∑ n ∈ Icc 1 N, F (t*n)) ≤ C/t) :
    (∑ i ∈ frequencies S N, |bval S y i| * F (size x P i)) ≤
      2*C*(energyFactor x P R * halfNorm R S y) := by
  have hh := H_pos hx
  calc
    _ ≤ ∑ k ∈ keys S, ∑ n ∈ Icc 1 N, |bval S y (k,n)| * F (size x P (k,n)) :=
      all_freq_le S N _ (fun _ ↦ mul_nonneg (abs_nonneg _) (hf _))
    _ ≤ C/(H x/P) * ∑ k ∈ keys S, (k:ℝ)*|coeff S y k| := by
      rw [mul_sum]
      apply sum_le_sum
      intro k hk
      have hk0 := hS.keys.pos hk
      simp only [bval,size_eq,← mul_sum]
      exact (mul_le_mul_of_nonneg_left (hb (H x/P/k) (by positivity))
        (abs_nonneg (coeff S y k))).trans_eq (by field_simp)
    _ ≤ _ := (mul_le_mul_of_nonneg_left (coeff_first_half hr hS y)
      (div_nonneg hC (div_pos hh hp).le)).trans_eq (by unfold energyFactor; ring)

lemma mag_sum (hx : 1 ≤ x) (hp : 0 < P) (hr : 0 < R) (hS : Support S R)
    (y : ℕ → ℝ) (N : ℕ) :
    (∑ i ∈ frequencies S N, magnitude x P (bval S y) i) ≤
      8*(energyFactor x P R * halfNorm R S y) := by
  exact (moment_sum hx hp hr hS y N V (by norm_num : (0:ℝ) ≤ 4)
    V_nonneg (fun _ ht ↦ sum_V ht N)).trans_eq (by ring)

lemma mag_sqrt_sum (hx : 1 ≤ x) (hp : 0 < P) (hr : 0 < R) (hS : Support S R)
    (y : ℕ → ℝ) (N : ℕ) :
    (∑ i ∈ frequencies S N, magnitude x P (bval S y) i * Real.sqrt (size x P i)) ≤
      17*(energyFactor x P R * halfNorm R S y) := by
  simp only [magnitude,mul_assoc]
  exact (moment_sum hx hp hr hS y N (fun s ↦ V s * Real.sqrt s)
    (by norm_num : (0:ℝ) ≤ 8.5)
    (fun _ ↦ mul_nonneg (V_nonneg _) (Real.sqrt_nonneg _))
    (fun _ ht ↦ sum_V_sqrt ht N)).trans_eq (by ring)

lemma mag_second_sum (hx : 1 ≤ x) (hp : 0 < P) (hr : 0 < R) (hS : Support S R)
    (hK : KBound R K) (y : ℕ → ℝ) (N : ℕ) :
    (∑ i ∈ frequencies S N, magnitude x P (bval S y) i ^ 2) ≤
      7/(H x/P)^2 * (R^2 * K * halfNorm R S y^2) := by
  have hh := H_pos hx
  refine (all_freq_le S N _ (fun _ ↦ sq_nonneg _)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (coeff_second_half hr hS hK y)
    (by positivity : 0 ≤ 7/(H x/P)^2))
  rw [mul_sum]
  apply sum_le_sum
  intro k hk
  have hk0 := hS.keys.pos hk
  simp only [magnitude,bval,size_eq,mul_pow,← mul_sum]
  exact (mul_le_mul_of_nonneg_left (sum_V_sq (by positivity : 0 < H x/P/k) N)
    (sq_nonneg |coeff S y k|)).trans_eq (by field_simp)

end Ptwo.Bil
