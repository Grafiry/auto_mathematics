import Ptwo.Gram

/-!
# A finite symmetric quadratic upper bound

The weighted row inequality below is a two-variable square summed
over ordered pairs. It controls arbitrary real vectors. An upper
solution for the fixed point gives a bound valid without solving a
linear system.
-/

noncomputable section
open Finset
namespace Ptwo.Gram

def dot (I : Finset ℕ) (a b : ℕ → ℝ) := ∑ i ∈ I, a i * b i

def applyC (I : Finset ℕ) (C : ℕ → ℕ → ℝ) (x : ℕ → ℝ) (i : ℕ) :=
  ∑ j ∈ I, C i j * x j

def bil (I : Finset ℕ) (C : ℕ → ℕ → ℝ) (x y : ℕ → ℝ) :=
  ∑ i ∈ I, ∑ j ∈ I, C i j * x i * y j

def diag (I : Finset ℕ) (t x : ℕ → ℝ) := ∑ i ∈ I, x i ^ 2 / t i

def form (I : Finset ℕ) (t D : ℕ → ℝ) (C : ℕ → ℕ → ℝ) (x : ℕ → ℝ) :=
  2 * dot I D x - diag I t x + bil I C x x

structure MatrixOK (I : Finset ℕ) (C : ℕ → ℕ → ℝ) : Prop where
  symm : ∀ i ∈ I, ∀ j ∈ I, C i j = C j i
  nonneg : ∀ i ∈ I, ∀ j ∈ I, 0 ≤ C i j

def scaled (t D : ℕ → ℝ) (i : ℕ) := t i * D i

variable {I : Finset ℕ} {t D u : ℕ → ℝ} {C : ℕ → ℕ → ℝ}

theorem bil_dot (I : Finset ℕ) (C : ℕ → ℕ → ℝ) (x y : ℕ → ℝ) :
    bil I C x y = dot I x (applyC I C y) := by
  unfold bil dot applyC
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun j _ => by ring

theorem bil_symm (hC : MatrixOK I C) (x y : ℕ → ℝ) : bil I C x y = bil I C y x := by
  unfold bil
  rw [sum_comm]
  refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
  rw [hC.symm j hj i hi]
  ring

private theorem pair_amgm {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (x y : ℝ) :
    2*x*y ≤ x^2/u * v + y^2/v * u := by
  field_simp
  nlinarith only [sq_nonneg (x*v-y*u)]

theorem row_bound (hC : MatrixOK I C) (hu : ∀ i ∈ I, 0 < u i) (x : ℕ → ℝ) :
    bil I C x x ≤ ∑ i ∈ I, x i^2 / u i * applyC I C u i := by
  let a := fun i => x i^2/u i
  have he : 2 * bil I C x x ≤ bil I C a u + bil I C u a := by
    unfold bil
    rw [mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun i hi => ?_
    rw [mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun j hj => ?_
    have h := mul_le_mul_of_nonneg_left (pair_amgm (hu i hi) (hu j hj) (x i) (x j))
      (hC.nonneg i hi j hj)
    unfold a
    linarith only [h]
  rw [bil_symm hC u a, bil_dot I C a u] at he
  change bil I C x x ≤ dot I a (applyC I C u)
  linarith only [he]

theorem super_bound (hC : MatrixOK I C) (hd : Positive I D) (hu : ∀ i ∈ I, 0 < u i)
    (hs : ∀ i ∈ I, D i + applyC I C u i ≤ u i/t i) (x : ℕ → ℝ) :
    form I t D C x ≤ dot I D u := by
  unfold form
  refine (add_le_add le_rfl (row_bound hC hu x)).trans ?_
  unfold dot diag
  rw [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  have h₁ : 2*D i*x i ≤ D i*u i + x i^2/u i * D i := by
    have h := mul_nonneg (hd i hi) (sq_nonneg (x i-u i))
    have := hu i hi
    field_simp
    nlinarith only [h]
  have h₂ := mul_le_mul_of_nonneg_left (hs i hi)
    (div_nonneg (sq_nonneg (x i)) (hu i hi).le)
  have h₃ : x i^2/u i * (u i/t i) = x i^2/t i := by
    rw [← mul_div_assoc, div_mul_cancel₀ _ (hu i hi).ne']
  rw [h₃] at h₂
  linarith only [h₁,h₂]

end Ptwo.Gram
