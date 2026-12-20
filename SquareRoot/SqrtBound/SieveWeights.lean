import SqrtBound.SieveInputs

/-!
Passage from the unweighted sieve to arbitrary nonnegative real weights.
The printed theorem fixes the coefficients uniformly in the sequence and
in X.  Thus a weighted sum of singleton inequalities suffices.  All sums
in this argument are finite.
-/

noncomputable section
open scoped BigOperators
namespace RootSieve.Sieve

def weightedRem (S : Finset ℕ) (w : ℕ → ℝ) (X : ℝ) (d : ℕ) : ℝ :=
  (∑ j ∈ S, w j * hit j d) - X / d

private lemma sum_piece (S : Finset ℕ) (w : ℕ → ℝ) (M N y : ℝ)
    (a b : ℕ → ℝ) (R : ℕ → ℕ → ℝ) :
    (∑ j ∈ S, w j * piece M N y a b (R j)) =
      piece M N y a b (fun d ↦ ∑ j ∈ S, w j * R j d) := by
  simp only [piece, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro m _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro n _
  apply Finset.sum_congr rfl
  intro j _
  ring

private lemma rem_singleton (S : Finset ℕ) (w : ℕ → ℝ) (X x : ℝ)
    (hx : (∑ j ∈ S, w j) * x = X) :
    (fun d ↦ ∑ j ∈ S, w j * rem {j} x d) = weightedRem S w X := by
  funext d
  simp only [rem, Finset.sum_singleton, mul_sub, Finset.sum_sub_distrib, weightedRem,
    ← Finset.sum_mul, ← hx, mul_div_assoc]

private lemma mask_bound (y : ℝ) (a : ℕ → ℝ) (ha : ∀ j, |a j| ≤ 1) :
    UnitCoeffs (fun j ↦ if j ∣ P y then (a j : ℂ) else 0) := by
  intro j
  dsimp only
  split
  · simpa using ha j
  · simp

private lemma piece_eq_form (M N y : ℝ) (a b : ℕ → ℝ) (R : ℕ → ℝ) :
    (piece M N y a b R : ℂ) =
    form R M N (fun j ↦ if j ∣ P y then (a j : ℂ) else 0)
      (fun j ↦ if j ∣ P y then (b j : ℂ) else 0) := by
  simp only [piece, form, Complex.ofReal_sum, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro m _
  by_cases hm : m ∣ P y
  · simp only [hm, ↓reduceIte, Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro n _
    by_cases hn : n ∣ P y <;> simp [hn]
  · simp [hm]

private lemma piece_le {M N y B : ℝ} {a b : ℕ → ℝ} {R : ℕ → ℝ}
    (ha : ∀ j, |a j| ≤ 1) (hb : ∀ j, |b j| ≤ 1)
    (hu : ∀ u v, UnitCoeffs u → UnitCoeffs v → ‖form R M N u v‖ ≤ B) :
    piece M N y a b R ≤ B := by
  have h := hu _ _ (mask_bound y a ha) (mask_bound y b hb)
  rw [← piece_eq_form, Complex.norm_real, Real.norm_eq_abs] at h
  exact (le_abs_self _).trans h

private lemma piece_congr {M N y : ℝ} {a b : ℕ → ℝ} {R R' : ℕ → ℝ}
    (hr : ∀ d, 0 < d → R d = R' d) :
    piece M N y a b R = piece M N y a b R' := by
  apply Finset.sum_congr rfl
  intro m hm
  apply Finset.sum_congr rfl
  intro n hn
  have hm' : 0 < m := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
  have hn' : 0 < n := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
  rw [hr _ (Nat.mul_pos hm' hn')]

/-- The exact weighted specialization of the upper bound.  In particular,
no estimate is needed for zero moduli or for a rounded approximation to w. -/
theorem weighted_upper {M N y ε F B X : ℝ} {a b : ℕ → ℕ → ℝ}
    {S : Finset ℕ} {w R : ℕ → ℝ}
    (ha : ∀ l j, |a l j| ≤ 1) (hb : ∀ l j, |b l j| ≤ 1)
    (hU : ∀ A : Finset ℕ, (∀ j ∈ A, 0 < j) → ∀ x : ℝ, 0 < x →
      (∑ j ∈ A, sift y j) ≤ x * (Q y)⁻¹ * F +
        ∑ l ∈ indices ε, piece M N y (a l) (b l) (rem A x))
    (hS : ∀ j ∈ S, 0 < j) (hw : ∀ j ∈ S, 0 ≤ w j)
    (hmass : 0 < ∑ j ∈ S, w j) (hX : 0 < X)
    (hr : ∀ d, 0 < d → weightedRem S w X d = R d)
    (hu : ∀ u v, UnitCoeffs u → UnitCoeffs v → ‖form R M N u v‖ ≤ B) :
    (∑ j ∈ S, w j * sift y j) ≤ X * (Q y)⁻¹ * F + (indices ε).card * B := by
  let x := X / ∑ j ∈ S, w j
  have hx : 0 < x := div_pos hX hmass
  have hxe : (∑ j ∈ S, w j) * x = X := mul_div_cancel₀ _ hmass.ne'
  calc
    _ ≤ ∑ j ∈ S, w j * (x * (Q y)⁻¹ * F +
          ∑ l ∈ indices ε, piece M N y (a l) (b l) (rem {j} x)) := by
      apply Finset.sum_le_sum
      intro j hj
      apply mul_le_mul_of_nonneg_left _ (hw j hj)
      simpa using hU {j} (by simpa using hS j hj) x hx
    _ = X * (Q y)⁻¹ * F +
          ∑ l ∈ indices ε, piece M N y (a l) (b l) (weightedRem S w X) := by
      simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      · rw [← Finset.sum_mul, ← mul_assoc, ← mul_assoc, hxe]
      · rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro l _
        rw [sum_piece S w M N y (a l) (b l) (fun j ↦ rem {j} x),
          rem_singleton S w X x hxe]
    _ ≤ X * (Q y)⁻¹ * F + ∑ _l ∈ indices ε, B := by
      apply add_le_add_right
      apply Finset.sum_le_sum
      intro l _
      rw [piece_congr hr]
      exact piece_le (ha l) (hb l) hu
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

end RootSieve.Sieve
