import Ptwo.HighScale
import Ptwo.PackPrime

/-! Consecutive logarithmic blocks and the exact coefficient conditions
for high marked primes. -/
noncomputable section
open Real Finset
namespace Ptwo.High

def qualified (Z r : ℝ) :=
  (Full.support r).filter fun (q : ℕ) ↦ q.Prime ∧ Z ≤ (q:ℝ)

def marks (x : ℝ) := slab (0.35 * L x) (L x)
def slot (x : ℝ) (p : ℕ) := ⌊(Real.log p - 0.35 * L x)/width⌋₊
def lower (x : ℝ) (j : ℕ) := 0.35*L x + j*width
def slots (x : ℝ) := (marks x).image (slot x)
def chunk (x : ℝ) (j : ℕ) := (marks x).filter fun p ↦ slot x p = j

def localRadius (l t : ℝ) := (l-t)/2 + 0.346
def bulkRadius (l u : ℝ) := (l-u+slack l u)/2

structure Available (l u : ℝ) : Prop where
  full : u+width ≤ l
  loglower : 100 ≤ u
  radius : 19 ≤ bulkRadius l u

structure Permit (x Z : ℝ) (p : ℕ) (S : Finset ℕ) (y : ℕ → ℝ) : Prop where
  support : ∀ d ∈ S, Squarefree d ∧ (d:ℝ) < Real.exp (L x/2) ∧ ∀ q ∈ d.primeFactors, q < p
  nonneg : 0 ≤ base S y
  head : L x - Real.log p ≤ (base S y)^2
  single : ∀ q : ℕ, q.Prime → Z ≤ (q:ℝ) → (∃ d ∈ S, q ∣ d) →
    min (base S y) (Real.sqrt (Real.log q)) ≤ onePrime S y q

def Strategy (x Z : ℝ) (S : ℕ → Finset ℕ) (y : ℕ → ℕ → ℝ) : Prop :=
  ∀ p ∈ marks x, Permit x Z p (S p) (y p)

def Priced (Z r y k c B : ℝ) : Prop :=
  ∃ w : ℕ → ℝ, Gram.Feasible (Full.support r) (qualified Z r) (Real.sqrt y) w ∧
    Gram.obj (Full.support r) (Full.weight k c r) w ≤ B

end Ptwo.High
