import Ptwo.BilHalfCount

/-! Reweighted Cauchy gives a genuine half-power saving in the second
denominator moment, with the same multiplicative majorant K. -/
noncomputable section
open Finset
open scoped BigOperators
namespace Ptwo.Bil
open Local

variable {S : Finset ℕ} {R K : ℝ}

lemma energy_half (hS : Support S R) (y : ℕ → ℝ) :
    (∑ k ∈ keys S, (k.totient:ℝ) *
        ∑ i ∈ fiber S k, wt i * val y i^2 * tilt R i) = halfNorm R S y ^ 2 := by
  simp only [mul_sum]
  rw [sum_keys' S (fun k i ↦ (k.totient:ℝ) * (wt i * val y i^2 * tilt R i)),
    sum_triples,halfNorm,sq,sum_mul]
  apply sum_congr rfl
  intro d hd
  rw [mul_sum]
  apply sum_congr rfl
  intro f hf
  calc
    _ = (∑ r ∈ (Nat.gcd d f).divisors, mult (Nat.gcd d f) r * (den d f r).totient) *
        (y d^2*y f^2*Real.sqrt (d/R)*Real.sqrt (f/R)) := by
      rw [sum_mul]
      apply sum_congr rfl
      intro r _
      rw [val_sq]
      simp only [wt,key,tilt]
      ring
    _ = _ := by rw [(hS.parts hd hf).moment_phi]; ring

lemma half_schwarz (hR : 0 < R) (hS : Support S R) (y : ℕ → ℝ) (k : ℕ) :
    |coeff S y k|^2 ≤ (∑ i ∈ fiber S k, halfWt R i) *
        ∑ i ∈ fiber S k, wt i * val y i^2 * tilt R i := by
  have ht : ∀ i ∈ fiber S k, 0 < tilt R i := fun i hi ↦ tilt_pos hR hS (mem_filter.mp hi).1
  let z (i : Trip) := val y i * tilt R i
  have he : coeff S y k = ∑ i ∈ fiber S k, halfWt R i * z i := by
    apply sum_congr rfl
    intro i hi
    have h := ht i hi
    unfold z halfWt
    field_simp
  have hw : ∀ i ∈ fiber S k, 0 ≤ halfWt R i :=
    fun i hi ↦ div_nonneg (wt_nonneg i) (ht i hi).le
  rw [sq_abs,he]
  refine (weighted_schwarz (fiber S k) (halfWt R) z hw).trans_eq ?_
  congr 1
  apply sum_congr rfl
  intro i hi
  have h := ht i hi
  unfold z halfWt
  field_simp

theorem coeff_second_half (hR : 0 < R) (hS : Support S R) (hK : KBound R K) (y : ℕ → ℝ) :
    ∑ k ∈ keys S, (k:ℝ)^2 * |coeff S y k|^2 ≤ R^2 * K * halfNorm R S y^2 := by
  rw [← energy_half hS y, mul_sum]
  apply sum_le_sum
  intro k hk
  have hk' := hS.keys k hk
  have hk0 : 0 < (k:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk'.1.ne_zero
  have hf : 0 ≤ ∑ i ∈ fiber S k, wt i * val y i^2 * tilt R i :=
    sum_nonneg fun i hi ↦ mul_nonneg (mul_nonneg (wt_nonneg _) (sq_nonneg _))
      (tilt_pos hR hS (mem_filter.mp hi).1).le
  refine (mul_le_mul_of_nonneg_left (half_schwarz hR hS y k)
    (sq_nonneg (k:ℝ))).trans ?_
  rw [← mul_assoc,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ hf
  calc
    _ ≤ (k:ℝ)^2 * (3^k.primeFactors.card * (R^2/k)) :=
      mul_le_mul_of_nonneg_left (fiber_mass_half hR hS hk) (sq_nonneg _)
    _ = R^2*((3:ℝ)^k.primeFactors.card*k) := by field_simp
    _ ≤ R^2*(K*k.totient) := mul_le_mul_of_nonneg_left (hK k hk'.1 hk'.2) (sq_nonneg _)
    _ = _ := by ring

end Ptwo.Bil
