import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Nat.Squarefree
import Mathlib.NumberTheory.Divisors

/-! Real open intervals, multiplicity, and common quadratic weights. -/
noncomputable section
open Finset
namespace Ptwo

def H (x : ℝ) := x + 1/2
def X (x : ℝ) := (H x)^2 + 1/4
def L (x : ℝ) := Real.log (x+1)
def W (v : ℝ) := if |v| ≤ 1 then (Real.cos (Real.pi*v/2))^2 else 0
def w (x : ℝ) (m : ℕ) := W (((m:ℝ)-X x)/H x)
def band (x : ℝ) : Finset ℕ :=
  (Icc 1 ⌊(x+1)^2⌋₊).filter fun m => x^2 < (m:ℝ) ∧ (m:ℝ) < (x+1)^2

def Omega (m : ℕ) : ℕ := m.primeFactorsList.length
def hits (x : ℝ) := (band x).filter fun m => Omega m ≤ 2

def ram (d b : ℕ) : ℝ :=
  ∏ r ∈ d.primeFactors, (if r ∣ b then 1 - (r:ℝ) else 1)
def U (S : Finset ℕ) (y : ℕ → ℝ) (b : ℕ) : ℝ :=
  ∑ d ∈ S, y d * ram d b
def base (S : Finset ℕ) (y : ℕ → ℝ) : ℝ := ∑ d ∈ S, y d
def onePrime (S : Finset ℕ) (y : ℕ → ℝ) (q : ℕ) : ℝ :=
  base S y - q * ∑ d ∈ S with q ∣ d, y d

def cost (x : ℝ) (a : ℕ) (S : Finset ℕ) (y : ℕ → ℝ) : ℝ :=
  (∑ m ∈ band x with a ∣ m, w x m * (U S y (m/a))^2) / H x

def sqNorm (S : Finset ℕ) (y : ℕ → ℝ) : ℝ :=
  ∑ d ∈ S, (d.totient:ℝ) * y d ^ 2

def localNorm (R c : ℝ) (S : Finset ℕ) (y : ℕ → ℝ) : ℝ :=
  ∑ d ∈ S, (d.totient:ℝ) * y d ^ 2 * (1+c*((d:ℝ)/R)^3)

def rowConst (R : ℝ) : ℝ :=
  if R < Real.exp 3 then 1.55 else if R < Real.exp 10 then 0.64 else 0.546

def MassBound : Prop := ∀ x : ℝ, 1 ≤ x →
  1 - 0.2/(H x)^3 < (∑ m ∈ band x, w x m) / H x
def LocalBound : Prop :=
  ∀ (x : ℝ) (a : ℕ) (R : ℝ) (S : Finset ℕ) (y : ℕ → ℝ),
    1 ≤ x → 1 ≤ a → 1 ≤ R → R^2 ≤ 2*H x/a →
    (∀ d ∈ S, Squarefree d ∧ (d:ℝ) ≤ R) →
      cost x a S y ≤ localNorm R (rowConst R) S y / a

def Existence : Prop :=
  ∀ x : ℝ, 1 ≤ x → ∃ m : ℕ, x^2 < m ∧ (m:ℝ) < (x+1)^2 ∧ Omega m ≤ 2
def Quantitative : Prop :=
  ∀ x : ℝ, 1 ≤ x → 14 ≤ L x → H x / (210 * L x) < ((hits x).card:ℝ)

end Ptwo
