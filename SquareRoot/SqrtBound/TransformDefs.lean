import SqrtBound.Wave
/-! Interface for a reciprocal van der Corput transform. -/
noncomputable section
open Finset
namespace RootSieve

def dual (L : ℝ) : Finset ℕ :=
  (upto (128*L)).filter fun l => L/128 ≤ (l:ℝ)

def radPhase (x : ℝ) (c k l : ℕ) : ℝ :=
  2 * Real.sqrt (x * k * l / c)

def saddle (M : ℕ) (x : ℝ) (c k l : ℕ) : ℝ :=
  Real.sqrt (x * k / ((M:ℝ)^2 * c * l))

def leading (ψ : ℝ → ℝ) (M : ℕ) (x : ℝ) (c k l : ℕ) : ℂ :=
  ((Real.sqrt ((M:ℝ)/(2*l)) : ℝ) : ℂ) *
    ((ψ (saddle M x c k l) * Real.sqrt (saddle M x c k l) : ℝ) : ℂ) *
    wave (radPhase x c k l + 1/8)

def bError (M F : ℝ) : ℝ := 1 + Real.log (2+F) + M/F + F/M^2

def ReciprocalBound : Prop :=
  ∀ ψ : ℝ → ℝ, Window ψ →
    ∃ A : ℝ, 1 ≤ A ∧ ∀ (M : ℕ) (x : ℝ) (c k : ℕ) (F : ℝ),
      1 ≤ M → 0 < x → 1 ≤ c → 1 ≤ k → 1 ≤ F →
      (M:ℝ)*F/8 ≤ x*k/c → x*k/c ≤ 32*M*F →
      ‖B ψ M x c k - ∑ l ∈ dual (F/M), leading ψ M x c k l‖ ≤ A * bError M F

end RootSieve
