import Ptwo.Defs

/-!
# Ordered Selberg squares and their normalized cost

The two finite index sets may contain extra terms. This allows whole
groups that straddle a threshold to be included. Order is needed only
through the inequality q < p for each prime q allowed in the support
for the marked prime p. The singleton condition is needed only for
primes occurring in that support.
-/

noncomputable section
open Finset
namespace Ptwo.Charge

structure Plan where
  marks : Finset ℕ
  repeats : Finset ℕ
  small : ℕ → Prop
  S : ℕ → Finset ℕ
  V : ℕ → Finset ℕ
  y : ℕ → ℕ → ℝ
  z : ℕ → ℕ → ℝ

structure Valid (ell Z : ℝ) (P : Plan) : Prop where
  zlo : 1 < Z
  zhi : Z ≤ Real.exp (ell/2)
  initial : ∀ q p : ℕ, q.Prime → p.Prime → q < p → P.small p → P.small q
  cover : ∀ p : ℕ, p.Prime → (p:ℝ) < Real.exp ell → p ∈ P.marks
  support : ∀ p : ℕ, p.Prime → (p:ℝ) < Real.exp ell → ∀ d ∈ P.S p,
    Squarefree d ∧ (d:ℝ) < Real.exp (ell/2) ∧ ∀ q ∈ d.primeFactors, q < p
  nonneg : ∀ p : ℕ, p.Prime → (p:ℝ) < Real.exp ell → 0 ≤ base (P.S p) (P.y p)
  small_head : ∀ p : ℕ, p.Prime → (p:ℝ) < Real.exp ell → P.small p →
    ell ≤ (base (P.S p) (P.y p))^2
  head : ∀ p : ℕ, p.Prime → (p:ℝ) < Real.exp ell → ¬ P.small p →
    ell - Real.log p ≤ (base (P.S p) (P.y p))^2
  single : ∀ p : ℕ, p.Prime → (p:ℝ) < Real.exp ell → ¬ P.small p →
    ∀ q : ℕ, q.Prime → ¬ P.small q → (∃ d ∈ P.S p, q ∣ d) →
      min (base (P.S p) (P.y p)) (Real.sqrt (Real.log q)) ≤ onePrime (P.S p) (P.y p) q
  square_cover : ∀ p : ℕ, p.Prime → (p:ℝ) < Z → ¬ P.small p → p ∈ P.repeats
  square_support : ∀ p : ℕ, p.Prime → (p:ℝ) < Z → ¬ P.small p → ∀ d ∈ P.V p,
    Squarefree d ∧ ∀ q ∈ d.primeFactors, q < p
  square_head : ∀ p : ℕ, p.Prime → (p:ℝ) < Z → ¬ P.small p →
    Real.sqrt (Real.log p) ≤ base (P.V p) (P.z p)

def tail (x ell Z : ℝ) := ell * (2/(Z-1) + 2*Real.exp (2*ell/3)/H x)

def total (x ell Z : ℝ) (P : Plan) :=
  (∑ p ∈ P.marks, cost x p (P.S p) (P.y p)) +
  (∑ p ∈ P.repeats, cost x (p^2) (P.V p) (P.z p)) + tail x ell Z

def largeSquare (Z : ℝ) (m : ℕ) : Prop :=
  ∃ p : ℕ, p.Prime ∧ Z ≤ p ∧ p^2 ∣ m

def mark (P : Plan) (m p : ℕ) : ℝ :=
  if p ∣ m then (U (P.S p) (P.y p) (m/p))^2 else 0

def repeatMark (P : Plan) (m p : ℕ) : ℝ :=
  if p^2 ∣ m then (U (P.V p) (P.z p) (m/p^2))^2 else 0

open Classical in
def charge (ell Z : ℝ) (P : Plan) (m : ℕ) :=
  (∑ p ∈ P.marks, mark P m p) + (∑ p ∈ P.repeats, repeatMark P m p) +
    if largeSquare Z m then ell else 0

end Ptwo.Charge
