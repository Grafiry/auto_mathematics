import Ptwo.Fixed
import Ptwo.Cells

namespace Ptwo.FullPrice

/-- Each field is a nonnegative integer in units of 10⁻¹⁰. -/
structure Rect where
  alphaLo : ℕ
  alphaHi : ℕ
  a1 : ℕ
  a2 : ℕ
  lo : ℕ
  hi : ℕ
  iz : ℕ
  deriving Repr, DecidableEq

noncomputable section
open Real Fixed

def cubicCV (r : ℝ) : ℝ :=
  if 16 ≤ r then 1.185 else if 10 ≤ r then 1.15 else if 5 ≤ r then 1.14
  else if 3.5 ≤ r then 1.09 else if 3 ≤ r then 0.98 else if 2 ≤ r then 0.8
  else if 1.5 ≤ r then 0.65 else if 1.1 ≤ r then 0.6 else if 0.694 ≤ r then 0.52
  else 0.14

def Regime (r k c cv cup : ℝ) : Prop :=
  0 < cv ∧ cup ≤ 1.9 ∧
    ((0.346 ≤ r ∧ k = 3 ∧ c = rowConst (exp r) ∧ cv ≤ cubicCV r ∧ 1.26 ≤ cup) ∨
      (19 ≤ r ∧ k = 1/2 ∧ c = 0.2 ∧ cv ≤ 0.963 ∧ 1.25 ≤ cup))

structure Covers (R : Rect) (Z r y cv cup : ℝ) : Prop where
  cv0 : 0.9 ≤ cv
  alphaLo : value R.alphaLo ≤ Real.sqrt (y/(r+cv))
  alphaHi : Real.sqrt (y/(r+cv)) ≤ value R.alphaHi
  iz : 1/Z ≤ value R.iz
  a1 : (cup-cv+(2*T Z+2)/(Z-1)+2/Real.sqrt Z+0.0004)/(r+cv) ≤ value R.a1
  a2 : (cv+0.0004)/(r+cv) ≤ value R.a2
  lo : value R.lo ≤ Real.sqrt (T Z/(r+cv))
  hi : Real.sqrt (min 1 ((r+2/Real.sqrt Z+0.0002+T Z/(Z-1))/(r+cv))) ≤ value R.hi

end

end Ptwo.FullPrice
