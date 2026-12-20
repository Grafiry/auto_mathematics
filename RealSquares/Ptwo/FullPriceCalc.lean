import Ptwo.FullPriceDefs

/-! Fixed-point upper sums for one high-prime rectangle. -/

open Ptwo.Fixed
namespace Ptwo.FullPrice

def node (R : Rect) (m i : ℕ) := R.lo + (R.hi-R.lo)*i/m

def upArea (R : Rect) :=
  (4*S + 2*mulU (mulU R.lo R.lo) R.lo)/3 + 1 +
     2*mulU (S-R.lo) R.a1 - 2*R.lo

def downArea (R : Rect) (r : ℕ) :=
  let v := S - (mulU r r + R.a2)
  if mulU R.lo R.lo ≤ v then
    (4*mulL v (sqrtL v) + 2*mulL (mulL R.lo R.lo) R.lo)/3 - 2*mulU v R.lo
  else 0

def upperU (R : Rect) (l : ℕ) := S + R.a1 - mulL l l

def upperEta (R : Rect) (l r : ℕ) :=
  divU (upArea R - divL (downArea R r) (upperU R l)) l + mulU (S + R.a1) R.iz

def upperD (R : Rect) (l r : ℕ) :=
  let u := upperU R l
  let z := mulU 10000061000 r
  if u ≤ S then min R.alphaHi z - divL (mulL (R.alphaLo-z) (S-u)) u
  else R.alphaHi - divL (R.alphaHi-z) u

def den (R : Rect) (l r : ℕ) := mulL (S - upperEta R l r) l

def density (R : Rect) (l r : ℕ) :=
  let d := upperD R l r
  divU (2 * mulU (upperU R l) (mulU d d)) (den R l r)

def validCell (R : Rect) (m i : ℕ) :=
  let l := node R m i
  let r := node R m (i+1)
  decide (0 < upperU R l) && decide (0 < den R l r)

def priceCell (R : Rect) (m i : ℕ) :=
  let l := node R m i
  let r := node R m (i+1)
  mulU (r-l) (density R l r)

def check (R : Rect) (m : ℕ) : Bool :=
  decide (0 < m) && decide (0 < R.lo) && decide (R.lo ≤ R.hi) &&
    decide (R.hi ≤ S) && (List.range m).all (validCell R m)

def correction (R : Rect) (m : ℕ) := ((List.range m).map (priceCell R m)).sum

end Ptwo.FullPrice
