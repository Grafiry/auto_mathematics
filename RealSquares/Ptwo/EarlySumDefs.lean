import Ptwo.EarlyBands

/-! The correction charged on one outer panel. -/

namespace Ptwo.Early
open Calc

def outerDisc (v : Run) (i : ℕ) : ℕ :=
  let a := outer v i
  let b := outer v (i+1)
  let l := Calc.init v a b
  let s := strip v l b
  discount s l (bias v l) (innerSum s (level s v.fine))

end Ptwo.Early
