import Ptwo.EarlyChecks
import Ptwo.HighDefs
import Ptwo.RepeatRange

/-! Interface for the interval between the small and high marked primes. -/
noncomputable section
open Finset Real
namespace Ptwo.Early
open Fixed Calc

def reserve (v : Run) : ℝ :=
  eg⁻¹*(1/value (endPt v) + Real.log (0.34999/value v.amax) -
    1/(2*((v.pmin:ℝ)-1)))

def paid (v : Run) := value (sumN (bill v) v.n)

structure Valid (v : Run) (x Z : ℝ) : Prop where
  hx : 1 ≤ x
  hl : 21.75 ≤ L x
  low : value v.low ≤ L x
  low21 : 21.75 ≤ value v.low
  lo : value v.a ≤ T Z / L x
  hi : T Z / L x ≤ value v.amax
  a : 0.03 ≤ value v.a
  b : value v.amax ≤ 0.2
  ep : value (endPt v) ≤ 0.36
  Zmin : (v.pmin:ℝ) ≤ Z
  pmin : 37 ≤ v.pmin
  rangeZ : Z ≤ Repeat.cutoff x
  k : 0.499 ≤ value v.scale
  kmax : (2*lam*value v.scale-1)*L x ≤ 1.2
  n : 0 < v.n
  fine : 0 < v.fine
  test : sumN (bill v) v.n < fail

def Result (v : Run) (x Z : ℝ) : Prop :=
  ∃ (S : ℕ → Finset ℕ) (y : ℕ → ℕ → ℝ),
    (∀ p ∈ Repeat.marks x Z, High.Permit x Z p (S p) (y p)) ∧
    (∑ p ∈ Repeat.marks x Z, cost x p (S p) (y p)) ≤ L x * V Z - reserve v + paid v

end Ptwo.Early
