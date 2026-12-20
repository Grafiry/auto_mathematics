import Ptwo.Fixed
import Ptwo.DickEval

/-!
# Integer certificates for the extended small-prime range

The inputs Hmax, A and E are in millionths. Internally every quantity
is expressed in units of 10⁻¹⁰. The mesh is uniform in L/T.
-/

open Ptwo.Fixed
namespace Ptwo.SmallWide

def micro (n : ℕ) := n * 10000
def start (A : ℕ) := divL S (micro A)
def factorLo (Hmax : ℕ) :=
  divL (5000000000 + divL 5950000000 (micro Hmax)) 10000120500

def grid (A i : ℕ) := start A + (20*S - start A)*i/256
def argument (Hmax A i : ℕ) := mulL (factorLo Hmax) (grid A i) - 5000000000
def denominator (Hmax A i : ℕ) :=
  mulL 9999990000 (DickTable.lo S (argument Hmax A i))
def premium (Hmax A i : ℕ) := divU S (denominator Hmax A i) - 5614594700
def term (Hmax A i : ℕ) := mulU (grid A (i+1) - grid A i) (premium Hmax A i)
def amount (Hmax A : ℕ) := ((List.range 256).map (term Hmax A)).sum

def earlyCheck (Hmax A E : ℕ) : Bool :=
  decide (0 < Hmax) && decide (Hmax ≤ 136000000) &&
  decide (50000 ≤ A) && decide (A ≤ 190000) &&
  (List.range 256).all (fun i => decide (0 < denominator Hmax A i)) &&
  decide (amount Hmax A + 1000000 ≤ micro E)

def check (Hmax A E : ℕ) : Bool :=
  (decide (A ≤ 50000) && decide (30 ≤ E)) || earlyCheck Hmax A E

end Ptwo.SmallWide
