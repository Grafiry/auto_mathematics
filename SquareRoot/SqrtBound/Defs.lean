import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Analysis.Complex.Basic

/-! Exact variables and the two assertions of the square-root interval paper. -/
noncomputable section
open Filter MeasureTheory
open scoped BigOperators Topology ContDiff
namespace RootSieve

def limitM (T η : ℝ) : ℝ := T ^ (1 - 2 * η)
def limitN (T η : ℝ) : ℝ := T ^ ((1:ℝ)/3 - 6 * η)
def upto (R : ℝ) : Finset ℕ := Finset.Icc 1 ⌊R⌋₊

def discrepancy (W : ℝ → ℝ) (T : ℝ) (d : ℕ) : ℝ :=
  (∑' k : ℤ, W (((d : ℝ) * (k : ℝ) - T^2) / T)) - T / d * ∫ y : ℝ, W y

def form (R : ℕ → ℝ) (M N : ℝ) (a b : ℕ → ℂ) : ℂ :=
  ∑ m ∈ upto M, ∑ n ∈ upto N, a m * b n * (R (m*n) : ℂ)

def UnitCoeffs (a : ℕ → ℂ) : Prop := ∀ j, ‖a j‖ ≤ 1

def BilinearBound : Prop :=
  ∀ W : ℝ → ℝ, ContDiff ℝ ∞ W → HasCompactSupport W →
    ∀ η : ℝ, 0 < η → η < 1/100 →
    ∀ δ : ℝ, 0 < δ → δ < η/8 →
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop,
      ∀ a b : ℕ → ℂ, UnitCoeffs a → UnitCoeffs b →
        ‖form (discrepancy W T) (limitM T η) (limitN T η) a b‖ ≤ C * T ^ (1-δ)

def primeRatio (z : ℝ) : ℝ :=
  ((Nat.primeCounting ⌊z + Real.sqrt z⌋₊ : ℝ) - Nat.primeCounting ⌊z⌋₊) *
    Real.log z / Real.sqrt z

def SquareRootUpper : Prop := limsup primeRatio atTop ≤ (3:ℝ)

def SquareRootEventual : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ z : ℝ in atTop, primeRatio z ≤ 3 + ε

end RootSieve
