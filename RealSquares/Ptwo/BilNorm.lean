import Ptwo.BilCount

/-! The square-sum of the combined coefficients uses the original totient
norm, with precisely the pointwise K bound. -/
noncomputable section
open Finset
open scoped BigOperators
namespace Ptwo.Bil
open Local

lemma weighted_schwarz {ι : Type*} (A : Finset ι) (w y : ι → ℝ)
    (hw : ∀ i ∈ A, 0 ≤ w i) :
    (∑ i ∈ A, w i * y i)^2 ≤ (∑ i ∈ A, w i) * ∑ i ∈ A, w i * y i^2 := by
  let f := fun i ↦ Real.sqrt (w i)
  let g := fun i ↦ f i * y i
  have he : ∀ i ∈ A, f i ^ 2 = w i := fun i hi ↦ Real.sq_sqrt (hw i hi)
  have h₁ : (∑ i ∈ A, w i * y i) = ∑ i ∈ A, f i * g i := by
    apply sum_congr rfl
    intro i hi
    unfold g
    rw [← mul_assoc,← sq,he i hi]
  have h₂ : (∑ i ∈ A, w i * y i^2) = ∑ i ∈ A, g i^2 := by
    apply sum_congr rfl
    intro i hi
    unfold g
    rw [mul_pow,he i hi]
  rw [h₁,h₂,← sum_congr (s₁:=A) rfl he]
  exact sum_mul_sq_le_sq_mul_sq _ _ _

variable {S : Finset ℕ} {R K : ℝ}

lemma energy (hS : Support S R) (y : ℕ → ℝ) :
    (∑ k ∈ keys S, (k.totient:ℝ) *
        ∑ i ∈ fiber S k, wt i * val y i^2) = sqNorm S y ^ 2 := by
  simp only [mul_sum]
  rw [sum_keys' S (fun k i ↦ (k.totient:ℝ) * (wt i * val y i^2)),sum_triples,
    sqNorm,sq,sum_mul]
  apply sum_congr rfl
  intro d hd
  rw [mul_sum]
  apply sum_congr rfl
  intro f hf
  calc
    _ = (∑ r ∈ (Nat.gcd d f).divisors, mult (Nat.gcd d f) r * (den d f r).totient) *
        (y d^2*y f^2) := by
      rw [sum_mul]
      apply sum_congr rfl
      intro r _
      rw [val_sq]
      simp only [wt,key]
      ring
    _ = _ := by rw [(hS.parts hd hf).moment_phi]; ring

lemma coeff_second (hS : Support S R) (hK : KBound R K) (y : ℕ → ℝ) :
    ∑ k ∈ keys S, (k:ℝ)^2 * |coeff S y k|^2 ≤ R^2 * K * sqNorm S y^2 := by
  rw [← energy hS y, mul_sum]
  apply sum_le_sum
  intro k hk
  have hk' := hS.keys k hk
  have hk0 : 0 < (k:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk'.1.ne_zero
  have hf : 0 ≤ ∑ i ∈ fiber S k, wt i * val y i^2 :=
    sum_nonneg fun i _ ↦ mul_nonneg (wt_nonneg _) (sq_nonneg _)
  rw [sq_abs,coeff]
  refine (mul_le_mul_of_nonneg_left (weighted_schwarz (fiber S k) wt (val y)
    (fun i _ ↦ wt_nonneg i)) (sq_nonneg (k:ℝ))).trans ?_
  rw [← mul_assoc,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ hf
  calc
    _ ≤ (k:ℝ)^2 * (3^k.primeFactors.card * (R^2/k)) :=
      mul_le_mul_of_nonneg_left (fiber_mass hS hk) (sq_nonneg _)
    _ = R^2*((3:ℝ)^k.primeFactors.card*k) := by field_simp
    _ ≤ R^2*(K*k.totient) := mul_le_mul_of_nonneg_left (hK k hk'.1 hk'.2) (sq_nonneg _)
    _ = _ := by ring

end Ptwo.Bil
