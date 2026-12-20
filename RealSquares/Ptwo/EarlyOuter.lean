import Ptwo.EarlyCalc

/-! Main and correction budgets in the reciprocal-prime coordinate.
Scale S = 10¹⁰. All columns are unsigned integers. -/
namespace Ptwo.Early.Calc
open Fixed

def sqLo (a : ℕ) := mulL a a
def sqHi (a : ℕ) := mulU a a
def iterLo (x : ℕ) : ℕ → ℕ
  | 0 => x
  | n+1 => let y := iterLo x n; sqLo y

def expLo (x : ℕ) := iterLo (S + x / 262144) 18
def negExpHi (x : ℕ) := divU S (expLo (min x (30*S)))
def twoExp (x : ℕ) := 2 * negExpHi (x/2)

structure Run where
  low : ℕ
  scale : ℕ
  a : ℕ
  amax : ℕ
  pmin : ℕ
  n : ℕ
  fine : ℕ
  deriving Repr, DecidableEq

def gap (v : Run) := divUp v.amax (v.pmin-1)
def twoRoot (v : Run) := divU (2*S) (sqrtL (v.pmin*S))
def bias0 (v : Run) := 2000000 + twoRoot v

def endPt (v : Run) :=
  3500000000 + divU (2000000 + twoExp (mulL 3500000000 v.low)) v.low

def outer (v : Run) (i : ℕ) := node v.a (endPt v) v.n i

def init (v : Run) (a b : ℕ) :=
  let span := mulU b (negExpHi (mulL (max v.a (a - gap v)) v.low - bias0 v))
  max v.a (a - min (gap v) span)

def bias (v : Run) (l : ℕ) :=
  let L := mulL l v.low
  divU (2000000 + min (twoRoot v) (twoExp (L - bias0 v))) L

def strip (v : Run) (l r : ℕ) : Strip :=
  let width := divU (gap v) l
  ⟨divL v.scale r - S/2, divU v.scale l - S/2,
   2*width + divUp width (v.pmin-1), sqrtL (divL S r - 10000120500),
   sqrtL (divL v.a r), v.pmin⟩

def level (s : Strip) (n : ℕ) := if s.zl ≥ 43500000000 then 1 else n

def discount (s : Strip) (l b k : ℕ) :=
  let den := mulL 9999990000 s.g
  mulU (divU S l - S) (divU S den - 5614594700) + divU (b+k) den

/-- A trapezoid bound for log(b/a). -/
def weight (a b : ℕ) := divUp ((b-a)*(b+a)*S) (2*a*b)

def admiss (s : Strip) :=
  0 < s.g ∧ 0 < s.h ∧ 0 < s.d ∧ 0 < s.x0 ∧ s.x0 ≤ S

instance (s : Strip) : Decidable (admiss s) := by unfold admiss; infer_instance

def rate (v : Run) (a b : ℕ) :=
  let l := init v a b
  let s := strip v l b
  let k := innerSum s (level s v.fine)
  if 0 < l ∧ 0 < mulL l v.low ∧ S/2 < s.g ∧ admiss s ∧ k < fail then
    mulU (weight a b) (discount s l (bias v l) k)
  else fail

def bill (v : Run) (i : ℕ) := rate v (outer v i) (outer v (i+1))

end Ptwo.Early.Calc
