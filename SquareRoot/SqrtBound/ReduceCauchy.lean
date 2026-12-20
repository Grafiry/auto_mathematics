import SqrtBound.Wave
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Cauchy's inequality and the expansion of the positive window

We use a bump with values in [0,1], identically one on [1,2].
The square is evaluated before any triangle inequality in the reciprocal
phases. In particular no absolute values are taken in the m-sum here.
-/

noncomputable section
open Finset
open scoped ComplexConjugate
namespace RootSieve.Reduce

variable {M N H : ℕ} {ψ : ℝ → ℝ} {a b : ℕ → ℂ}

theorem make_window : ∃ ψ : ℝ → ℝ, Window ψ ∧ ∀ v, ψ v ≤ 1 := by
  let f : ContDiffBump (3/2 : ℝ) := ⟨1/2, 1, by norm_num, by norm_num⟩
  refine ⟨f, ⟨f.contDiff, ?_, f.nonneg', ?_⟩, fun _ => f.le_one⟩
  · intro v hv
    apply f.zero_of_le_dist
    change (1:ℝ) ≤ dist v (3/2)
    rw [Real.dist_eq]
    by_contra! h
    obtain ⟨h₁, h₂⟩ := abs_lt.mp h
    exact hv ⟨by linarith, by linarith⟩
  · intro v hv
    apply le_of_eq
    symm
    apply f.one_of_mem_closedBall
    rw [Metric.mem_closedBall, Real.dist_eq]
    change |v-3/2| ≤ 1/2
    obtain ⟨h₁, h₂⟩ := hv
    exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem box_card (M : ℕ) : (box M).card = M := by
  rw [box, Nat.card_Ico]
  omega

def inner (N H : ℕ) (x : ℝ) (b : ℕ → ℂ) (m : ℕ) : ℂ :=
  ∑ n ∈ box N, b n * ∑ h ∈ Icc 1 H, wave (x*h / ((m:ℝ)*n))

def energy (ψ : ℝ → ℝ) (M N H : ℕ) (x : ℝ) (b : ℕ → ℂ) : ℝ :=
  ∑ m ∈ Icc 1 (3*M), ψ ((m:ℝ)/M) * ‖inner N H x b m‖^2

theorem energy_nonneg (hψ : Window ψ) (M N H : ℕ) (x : ℝ) (b : ℕ → ℂ) :
    0 ≤ energy ψ M N H x b :=
  sum_nonneg fun _ _ => mul_nonneg (hψ.nonneg _) (sq_nonneg _)

theorem cauchy (hψ : Window ψ) (hM : 1 ≤ M) (N H : ℕ) (x : ℝ) (ha : UnitCoeffs a)
    (b : ℕ → ℂ) :
    ‖S M N H x a b‖^2 ≤ M * energy ψ M N H x b := by
  have hsub : box M ⊆ Icc 1 (3*M) := by
    intro m hm
    obtain ⟨h₁, h₂⟩ := mem_Ico.mp hm
    exact mem_Icc.mpr ⟨by omega, by omega⟩
  have hdom : ∀ m ∈ box M, 1 ≤ ψ ((m:ℝ)/M) := by
    intro m hm
    obtain ⟨h₁, h₂⟩ := mem_Ico.mp hm
    apply hψ.major
    have hr : 0 < (M:ℝ) := by exact_mod_cast hM
    exact ⟨(one_le_div hr).mpr (Nat.cast_le.mpr h₁),
      (div_le_iff₀ hr).mpr (by exact_mod_cast h₂.le)⟩
  have hs : ‖S M N H x a b‖ ≤ ∑ m ∈ box M, ‖inner N H x b m‖ := by
    change ‖∑ m ∈ box M, a m * inner N H x b m‖ ≤ _
    refine norm_sum_le_of_le _ fun m _ => ?_
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (ha m)
  refine (pow_le_pow_left₀ (norm_nonneg _) hs 2).trans sq_sum_le_card_mul_sum_sq |>.trans ?_
  rw [box_card]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  calc
    _ ≤ ∑ m ∈ box M, ψ ((m:ℝ)/M) * ‖inner N H x b m‖^2 :=
      sum_le_sum fun m hm => le_mul_of_one_le_left (sq_nonneg _) (hdom m hm)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ =>
      mul_nonneg (hψ.nonneg _) (sq_nonneg _)

abbrev Pair := ℕ × ℕ
def ns (N : ℕ) := box N ×ˢ box N
def hs (H : ℕ) := Icc 1 H ×ˢ Icc 1 H

def cross (x : ℝ) (p q : Pair) (m : ℕ) : ℂ :=
  wave (x*q.1 / ((m:ℝ)*p.1)) * conj (wave (x*q.2 / ((m:ℝ)*p.2)))

def core (ψ : ℝ → ℝ) (M : ℕ) (x : ℝ) (p q : Pair) : ℂ :=
  ∑ m ∈ Icc 1 (3*M), (ψ ((m:ℝ)/M) : ℂ) * cross x p q m

private theorem expand_sq (N H : ℕ) (x : ℝ) (b : ℕ → ℂ) (m : ℕ) :
    (↑(‖inner N H x b m‖^2) : ℂ) =
      ∑ p ∈ ns N, ∑ q ∈ hs H, (b p.1 * conj (b p.2)) * cross x p q m := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
  simp only [inner, map_sum, map_mul]
  rw [sum_mul_sum]
  simp only [ns, hs, sum_product]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [mul_mul_mul_comm, sum_mul_sum]
  simp only [mul_sum, cross]

theorem expand_energy (ψ : ℝ → ℝ) (M N H : ℕ) (x : ℝ) (b : ℕ → ℂ) :
    (energy ψ M N H x b : ℂ) =
      ∑ p ∈ ns N, (b p.1 * conj (b p.2)) * ∑ q ∈ hs H, core ψ M x p q := by
  simp only [energy, Complex.ofReal_sum, Complex.ofReal_mul, expand_sq, core, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun p _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun q _ => sum_congr rfl fun m _ => ?_
  rw [mul_left_comm]

theorem energy_le (hψ : Window ψ) (M N H : ℕ) (x : ℝ) (hb : UnitCoeffs b) :
    energy ψ M N H x b ≤ ∑ p ∈ ns N, ‖∑ q ∈ hs H, core ψ M x p q‖ := by
  conv_lhs =>
    rw [← Real.norm_of_nonneg (energy_nonneg hψ M N H x b), ← Complex.norm_real, expand_energy]
  refine norm_sum_le_of_le _ fun p _ => ?_
  rw [norm_mul, norm_mul, Complex.norm_conj]
  exact mul_le_of_le_one_left (norm_nonneg _)
    ((mul_le_of_le_one_left (norm_nonneg _) (hb _)).trans (hb _))

end RootSieve.Reduce
