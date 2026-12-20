import Ptwo.EarlyNumeric

/-!
# Exact scalar tests for selecting the cutoff

This checker does not evaluate the expensive earlier-prime bill. It
uses only the fields of a run, its first and final coordinates, and
the indicated upper endpoint of the log range (in millionths).
-/

open Ptwo.Fixed Ptwo.Early.Calc
namespace Ptwo.Choose

def scaleCheck (k Hmax : ℕ) :=
  if Hmax = 0 then decide (2*10000120500*k ≤ S*S)
  else decide (2*10000120500*k*Hmax ≤ S*S*(Hmax+1200000))

def check (v : Run) (Hmax : ℕ) : Bool :=
  decide (217500000000 ≤ v.low) &&
    decide (300000000 ≤ v.a) && decide (v.a ≤ v.amax) &&
    decide (v.amax ≤ 2000000000) && decide (37 ≤ v.pmin) &&
    decide (v.a*v.pmin ≤ v.amax*(v.pmin-1)) &&
    decide (v.pmin*S < expLo (mulL v.a v.low - bias0 v)) &&
    decide (endPt v ≤ 3600000000) && decide (4990000000 ≤ v.scale) &&
    scaleCheck v.scale Hmax && decide (0 < v.n) && decide (0 < v.fine)

end Ptwo.Choose
