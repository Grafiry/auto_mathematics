import SqrtBound.MaskDefs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! Finite sums on the three interfaces in Section 4. -/
noncomputable section
open Finset Filter
open scoped BigOperators ContDiff ComplexConjugate
namespace RootSieve

def wave (x : ℝ) : ℂ := Complex.exp ((↑(2 * Real.pi * x) : ℂ) * Complex.I)

def box (N : ℕ) : Finset ℕ := Ico N (2*N)
def height (T η : ℝ) (M N : ℕ) : ℝ := M * (N : ℝ) / T^(1-η)

def S (M N H : ℕ) (x : ℝ) (a b : ℕ → ℂ) : ℂ :=
  ∑ m ∈ box M, a m * ∑ n ∈ box N, b n *
    ∑ h ∈ Icc 1 H, wave (x * h / ((m:ℝ)*n))

def SBound : Prop :=
  ∀ η : ℝ, 0 < η → η < 1/100 →
    ∀ δ : ℝ, 0 < δ → δ < η/8 →
    ∀ᶠ T : ℝ in atTop, ∀ M N : ℕ, 1 ≤ M → 1 ≤ N →
      (M:ℝ) ≤ limitM T η → (N:ℝ) ≤ limitN T η → 1 ≤ height T η M N →
      ∀ x : ℝ, T^2/2 ≤ x → x ≤ 2*T^2 →
      ∀ a b : ℕ → ℂ, UnitCoeffs a → UnitCoeffs b →
      ‖S M N ⌊height T η M N⌋₊ x a b‖ ≤ (M:ℝ)*N*T^(-δ)

structure Window (ψ : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ ψ
  supp : ∀ v, v ∉ Set.Icc (1/2 : ℝ) 3 → ψ v = 0
  nonneg : ∀ v, 0 ≤ ψ v
  major : ∀ v ∈ Set.Icc (1:ℝ) 2, 1 ≤ ψ v

/-- Positive integral triples d,r,s. -/
abbrev Triple := ℕ × ℕ × ℕ
def den (u : Triple) : ℕ := u.1 * u.2.1 * u.2.2
def valid (N D : ℕ) (u : Triple) : Prop :=
  D ≤ u.1 ∧ u.1 < 4*D ∧ u.1*u.2.1 ∈ box N ∧ u.1*u.2.2 ∈ box N ∧
    Nat.Coprime u.2.1 u.2.2

def B (ψ : ℝ → ℝ) (M : ℕ) (x : ℝ) (c k : ℕ) : ℂ :=
  ∑ m ∈ Icc 1 (3*M), (ψ ((m:ℝ) / M) : ℂ) * wave (x*k/((m:ℝ)*c))

def off (ψ : ℝ → ℝ) (M H : ℕ) (x : ℝ) (A : Finset Triple) (I : Finset ℕ) : ℝ :=
  ∑ u ∈ A, ‖∑ k ∈ I, (mult H u.2.1 u.2.2 k : ℂ) * B ψ M x (den u) k‖

def OffBound : Prop :=
  ∀ ψ : ℝ → ℝ, Window ψ → ∀ η : ℝ, 0 < η → η < 1/100 →
    ∀ δ : ℝ, 0 < δ → δ < η/4 →
    ∀ᶠ T : ℝ in atTop, ∀ M N : ℕ, 1 ≤ M → 1 ≤ N →
      (M:ℝ) ≤ limitM T η → (N:ℝ) ≤ limitN T η → 1 ≤ height T η M N →
      ∀ x : ℝ, T^2/2 ≤ x → x ≤ 2*T^2 →
      ∀ D K : ℕ, 1 ≤ D → D ≤ N → 1 ≤ K →
      (K:ℝ) ≤ height T η M N * ((N:ℝ)/D) →
      ∀ A : Finset Triple, (∀ u ∈ A, valid N D u) →
      ∀ I : Finset ℕ, I ⊆ Icc K (4*K) →
      off ψ M ⌊height T η M N⌋₊ x A I ≤ (M:ℝ)*N^2*T^(-δ)

end RootSieve
