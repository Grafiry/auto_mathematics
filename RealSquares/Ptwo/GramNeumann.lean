import Ptwo.GramEnvelope

/-!
# The six-term Neumann bound by finite square completion

A change of variables removes two consecutive terms of the Neumann
series exactly. After three steps a weighted row bound controls the
last quadratic form. This proof needs neither diagonalization nor
exchange of limits with finite sums.
-/

noncomputable section
open Finset
namespace Ptwo.Gram

def energy (I : Finset ℕ) (t D : ℕ → ℝ) := ∑ i ∈ I, t i * D i ^ 2

def step (I : Finset ℕ) (t : ℕ → ℝ) (C : ℕ → ℕ → ℝ) (D : ℕ → ℝ) :=
  applyC I C (scaled t D)

def pairCost (I : Finset ℕ) (t : ℕ → ℝ) (C : ℕ → ℕ → ℝ) (D : ℕ → ℝ) :=
  energy I t D + dot I (scaled t D) (step I t C D)

def six (I : Finset ℕ) (t D : ℕ → ℝ) (C : ℕ → ℕ → ℝ) (η : ℝ) :=
  let D₁ := step I t C D
  let D₂ := step I t C D₁
  let D₃ := step I t C D₂
  pairCost I t C D + pairCost I t C D₁ + pairCost I t C D₂ +
    energy I t D₃ / (1-η)

def RowTest (I : Finset ℕ) (t : ℕ → ℝ) (C : ℕ → ℕ → ℝ) (h : ℕ → ℝ) (η : ℝ) :=
  ∀ i ∈ I, applyC I C (scaled t h) i ≤ η * h i

variable {I : Finset ℕ} {t h : ℕ → ℝ} {C : ℕ → ℕ → ℝ} {η : ℝ}

theorem bil_bound (hc : MatrixOK I C) (ht : ∀ i ∈ I, 0 < t i)
    (hh : ∀ i ∈ I, 0 < h i) (hr : RowTest I t C h η) (x : ℕ → ℝ) :
    bil I C x x ≤ η * diag I t x := by
  have hu : ∀ i ∈ I, 0 < scaled t h i := fun i hi => mul_pos (ht i hi) (hh i hi)
  refine (row_bound hc hu x).trans ?_
  rw [diag, mul_sum]
  refine sum_le_sum fun i hi => ?_
  refine (mul_le_mul_of_nonneg_left (hr i hi)
    (div_nonneg (sq_nonneg (x i)) (hu i hi).le)).trans_eq ?_
  have h₁ := ht i hi
  have h₂ := hh i hi
  unfold scaled
  field_simp

private theorem one_tail {t η : ℝ} (ht : 0 < t) (hη : η < 1) (x D : ℝ) :
    2*(D*x) - x^2/t + η*(x^2/t) ≤ (t*D^2)/(1-η) := by
  have hd := sub_pos.mpr hη
  field_simp
  nlinarith only [sq_nonneg (t*D - (1-η)*x)]

theorem form_tail (hc : MatrixOK I C) (ht : ∀ i ∈ I, 0 < t i)
    (hh : ∀ i ∈ I, 0 < h i) (hr : RowTest I t C h η) (hη : η < 1)
    (D x : ℕ → ℝ) :
    form I t D C x ≤ energy I t D / (1-η) := by
  unfold form
  refine (add_le_add le_rfl (bil_bound hc ht hh hr x)).trans ?_
  unfold dot diag energy
  rw [div_eq_mul_inv, sum_mul, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  rw [← div_eq_mul_inv]
  exact one_tail (ht i hi) hη _ _

private theorem bil_shift (hc : MatrixOK I C) (x a : ℕ → ℝ) :
    let r := fun i => x i - a i
    bil I C x x = bil I C r r + 2*dot I r (applyC I C a) + dot I a (applyC I C a) := by
  intro r
  calc
    _ = bil I C r r + bil I C r a + bil I C a r + bil I C a a := by
      unfold bil
      simp only [← sum_add_distrib]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by unfold r; ring
    _ = _ := by rw [bil_symm hc a r, bil_dot I C r a, bil_dot I C a a]; ring

theorem form_step (hc : MatrixOK I C) (ht : ∀ i ∈ I, 0 < t i) (D x : ℕ → ℝ) :
    form I t D C x = pairCost I t C D +
      form I t (step I t C D) C (fun i => x i - scaled t D i) := by
  let r := fun i => x i - scaled t D i
  have he : 2*dot I D x - diag I t x = energy I t D - diag I t r := by
    unfold dot diag energy
    rw [mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun i hi => ?_
    have := ht i hi
    unfold r scaled
    field_simp
    ring
  have hx : dot I r (step I t C D) = dot I (step I t C D) r :=
    sum_congr rfl fun _ _ => mul_comm _ _
  change 2*dot I D x - diag I t x + bil I C x x =
    pairCost I t C D + (2*dot I (step I t C D) r - diag I t r + bil I C r r)
  rw [he, bil_shift hc x (scaled t D), ← hx]
  unfold pairCost step r
  ring

theorem six_bound (hc : MatrixOK I C) (ht : ∀ i ∈ I, 0 < t i)
    (hh : ∀ i ∈ I, 0 < h i) (hr : RowTest I t C h η) (hη : η < 1)
    (D x : ℕ → ℝ) :
    form I t D C x ≤ six I t D C η := by
  rw [form_step hc ht, form_step hc ht, form_step hc ht]
  unfold six
  simp only [add_assoc]
  exact add_le_add le_rfl (add_le_add le_rfl (add_le_add le_rfl (form_tail hc ht hh hr hη _ _)))

theorem direct_six {S : Finset ℕ} {g D : ℕ → ℝ} {A : ℝ}
    (hd : Data S I g) (hA : 0 ≤ A) (he : Envelope S I g A t D C)
    (hc : MatrixOK I C) (ht : ∀ i ∈ I, 0 < t i)
    (hh : ∀ i ∈ I, 0 < h i) (hr : RowTest I t C h η) (hη : η < 1) :
    ∃ y, Feasible S I A y ∧ obj S g y ≤ A^2/G S g + six I t D C η :=
  of_form_bound hd hA he fun x _ => six_bound hc ht hh hr hη D x

end Ptwo.Gram
