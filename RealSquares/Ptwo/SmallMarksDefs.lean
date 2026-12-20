import Ptwo.CellMassOdd
import Ptwo.Gram

/-! Small marked primes on a real logarithmic panel. -/

noncomputable section
open Finset
namespace Ptwo.SmallMarks

structure Strategy (x Z : ℝ) (S : ℕ → Finset ℕ) (y : ℕ → ℕ → ℝ) : Prop where
  support : ∀ p ∈ below Z, ∀ d ∈ S p,
    Squarefree d ∧ (d:ℝ) < Real.exp (L x/2) ∧ ∀ q ∈ d.primeFactors, q < p
  nonneg : ∀ p ∈ below Z, 0 ≤ base (S p) (y p)
  head : ∀ p ∈ below Z, (base (S p) (y p))^2 = L x

def texp (U : ℝ) := 2 / (lam*U)

def moment (A : Finset ℕ) (t : ℝ) := ∑ d ∈ A, Real.exp (t*Real.log d) / d.totient

def radius (x : ℝ) (p : ℕ) := Real.sqrt (2*H x / p)

def eps (x a u : ℝ) := Real.exp (6.4-a*L x/u)

def weights (R : ℝ) (d : ℕ) := 1 / ((d.totient:ℝ) * (1+0.546*((d:ℝ)/R)^3))

structure Products (p : ℕ) (A : Finset ℕ) : Prop where
  one : 1 ∈ A
  sf : ∀ d ∈ A, Squarefree d
  earlier : ∀ d ∈ A, ∀ q ∈ d.primeFactors, q < p
  mass : moment A 0 = eg*T p
  upper : ∀ U : ℝ, T p ≤ U →
    moment A (texp U) ≤ eg*T p * Real.exp (texp U * Real.log 2 + 6.4*T p/U)

end Ptwo.SmallMarks
