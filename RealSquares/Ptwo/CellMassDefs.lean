import Ptwo.DickmanDefs
import Ptwo.Product
import Ptwo.GramDefs

/-!
# Public interface for the discrete measure on the infinite ray

r is the unnormalized logarithmic budget. The returned masses already
contain the thinning factor β and are directly dominated by the
admissible local or bilinear weights.
-/

noncomputable section
open Finset
namespace Ptwo.CellMass

def B (c u : ℝ) : ℝ :=
  if 0 ≤ u then 1 / (1+c*Real.exp (-3*u)) else 0

def Capacity (j : ℝ → ℝ) (c κ β : ℝ) : Prop :=
  ∀ v : ℝ, 0 ≤ v →
    β * F j (T 3) v ≤ B c (v+κ) + B c (v+κ - Real.log 2)

structure Enclosure (j : ℝ → ℝ) (y r c β R : ℝ) (S : Finset ℕ) (g : ℕ → ℝ) : Prop where
  one : 1 ∈ S
  pos : ∀ d ∈ S, 0 < g d
  sf : ∀ d ∈ S, Squarefree d
  size : ∀ d ∈ S, (d:ℝ) ≤ R
  support : ∀ d ∈ S, ∀ q ∈ d.primeFactors, (q:ℝ) < y
  dominated : ∀ d ∈ S, g d ≤ 1 / ((d.totient:ℝ) * (1+c*((d:ℝ)/R)^3))
  mass : Gram.G S g = β * F j (T y) r
  lower : ∀ q : ℕ, q.Prime → 3 ≤ q → (q:ℝ) < y →
    β * F j (T y) (r - right q) ≤ Gram.J S g q
  upper : ∀ q : ℕ, q.Prime → 3 ≤ q → (q:ℝ) < y →
    Gram.J S g q ≤ β * factor q * F j (T y) (r - T q)
  pair : ∀ q v : ℕ, q.Prime → v.Prime → q ≠ v → 3 ≤ q → 3 ≤ v → (q:ℝ) < y → (v:ℝ) < y →
    β * F j (T y) (r - right q - right v) ≤ Gram.Hpair S g q v

end Ptwo.CellMass
