import Ptwo.HighData
import Ptwo.EarlyNumeric
import Ptwo.ChooseCalc
import Ptwo.SmallWide

/-! A row connects a lower log endpoint and the earlier-prime run
to the upper budget, the small-prime surcharge, and the high cutoff.
Only the middle-price equality is supplied separately. -/
namespace Ptwo.Finish
open Fixed Early.Calc High

structure Row where
  run : Run
  upper : ℕ
  massUpper : ℕ
  extra : ℕ
  cap : ℕ
  paid : ℕ
  logWitness : ℕ

def Exact (r : Row) : Prop := sumN (bill r.run) r.run.n = r.paid

def EarlyImp : Prop := ∀ v x Z, Early.Valid v x Z → Early.Result v x Z

def StrongHigh : Prop := ∀ s ∈ High.scenes, High.Result s

def Fit (r : Row) (x : ℝ) : Prop :=
  value r.run.low ≤ L x ∧ (r.upper = 0 ∨ L x ≤ (r.upper:ℝ)/1000000)

def negLower (n : ℕ) := iterLo (S - divUp n 65536) 16

def invLoss (v : Run) := divUp S (2*(v.pmin-1))
def income (r : Row) :=
  mulL 5614594700 (divL S (endPt r.run) + r.logWitness - invLoss r.run)

def repeatCode (v : Run) := if 400000000000 ≤ v.low then 3720000000 else 4830000000
def repeatPay (v : Run) := divUp (repeatCode v) (v.pmin-1)
def tailPay (v : Run) := mulU (mulU 34100000000 v.low) (negExpHi (v.low/3))

def debit (r : Row) :=
  50000000 + micro r.extra + micro r.cap + repeatPay r.run + tailPay r.run + r.paid

def budget (r : Row) : Bool :=
  decide (0 < r.run.amax) &&
  decide (r.run.amax ≤ mulL 3499900000 (negLower r.logWitness)) &&
  decide (invLoss r.run ≤ divL S (endPt r.run) + r.logWitness) &&
  decide (0 < endPt r.run) && decide (debit r < income r)

def compatible (r : Row) (s : Scene) : Bool :=
  decide (s.a0 ≤ r.run.a) && decide (r.run.amax ≤ s.a1) &&
  decide (37 ≤ s.pmin) && decide (s.pmin ≤ r.run.pmin) &&
  decide (s.ceiling ≤ r.cap)

/-- Walk down the reciprocal logarithm interval. A row can only reduce
the frontier when its entire bridge is covered. -/
def walk (r : Row) : List Scene → ℕ → ℕ
  | [], t => t
  | s::ss, t => if compatible r s && decide (t ≤ s.hi)
      then walk r ss (min t s.lo) else walk r ss t

def top (r : Row) := divUp (1000000*S) r.run.low
def bottom (r : Row) := walk r High.scenes (top r)
def highOK (r : Row) : Bool :=
  decide (0 < r.run.low) && decide (bottom r < top r) &&
    (if r.upper = 0 then decide (bottom r = 0) else decide (bottom r*r.upper ≤ 1000000000000))

def ready (r : Row) : Bool :=
  Choose.check r.run r.upper &&
  decide (r.run.amax ≤ micro r.massUpper) &&
  decide (r.paid < fail) && highOK r && budget r

def chain : List Row → ℕ → Bool
  | [], _ => false
  | r::rs, t => decide (r.run.low ≤ t) &&
    (decide (r.upper = 0) || chain rs (micro r.upper))

end Ptwo.Finish
