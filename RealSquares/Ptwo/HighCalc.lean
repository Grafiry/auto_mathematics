import Ptwo.HighScene
import Ptwo.FullPriceCalc

/-! Directed integer arithmetic for outer high-price panels. A coarse
panel reuses a single correction per mode. The elementary head term is
integrated on a finer mesh. -/
namespace Ptwo.High
open Fixed

def bias (s : Scene) (n : ℕ) := (n + 100*s.logUpper) * 100 * s.hi
def rise (s : Scene) (b : ℕ) :=
  min ((b - (5000000000+bias s 1852))/2) ((b - 2*bias s 1852)/6)
def fall (s : Scene) (b : ℕ) :=
  max ((3*(S-b)-4*bias s 1778)/5)
    (max ((5*(S-b)-7*bias s 1584)/9) ((11*(S-b)-15*bias s 1672)/19))
def lowerGain (s : Scene) (b c : ℕ) := min (rise s b) (fall s (c+1))
def upperGain (s : Scene) (b c : ℕ) := min (rise s c) (fall s (b+1))
def gain (s : Scene) (b : ℕ) := lowerGain s b b

def validMesh (s : Scene) (m : Mesh) : Bool :=
  decide (0 < m.rows) && decide (0 < m.cuts) &&
  (decide (m.last < m.first) ||
    (decide (1000 ≤ s.hi) && decide (100*s.h1 ≤ m.first) &&
     decide (m.last+1+36*s.h1 ≤ S) &&
     decide (0 < lowerGain s m.first m.last) &&
     decide (38*s.h1 + (m.last+1) ≤ S + lowerGain s m.first m.last)))

/-- Dyadic-normalized layer data. Y bounds the normalized head gap.
G bounds twice the normalized radius minus Y. -/
structure Band where
  yl : ℕ
  yh : ℕ
  gl : ℕ
  gh : ℕ
  deriving Repr

def start : ℕ := 3499950000
def finish : ℕ := 10000100000
def point (m : Mesh) (i : ℕ) := start + (finish-start)*i/(m.rows*m.cuts)

def drift (s : Scene) (l : ℕ) :=
  if 180450*s.hi ≤ l then 2*s.hi else
  if 150450*s.hi ≤ l then 12*s.hi else
  if 120450*s.hi ≤ l then 51*s.hi else
  if 90450*s.hi ≤ l then 230*s.hi else 450*s.hi

def pLo (s : Scene) (l : ℕ) := max 3500000000 (l - drift s l)
def pHi (s : Scene) (r : ℕ) := min S (r+2*s.hi)
def bLo (s : Scene) (m : Mesh) (l : ℕ) := max m.first (pLo s l - 6800*s.hi)
def bHi (s : Scene) (m : Mesh) (r : ℕ) := min (m.last+1) (pHi s r)

def maybeLocal (s : Scene) (m : Mesh) (l r : ℕ) : Bool :=
  decide (pLo s l < m.first+6800*s.hi) || decide (m.last+1 ≤ pHi s r)
def maybeBulk (s : Scene) (m : Mesh) (l r : ℕ) : Bool :=
  decide (m.first ≤ m.last) && decide (bLo s m l ≤ bHi s m r)

def directBand (s : Scene) (l r : ℕ) : Band :=
  ⟨S-pHi s r,S-pLo s l,6920*s.lo,6920*s.hi⟩
def commonBand (s : Scene) (m : Mesh) (l r : ℕ) : Band :=
  let b := bLo s m l
  let c := bHi s m r
  ⟨S-c,S-b,lowerGain s b c,upperGain s b c⟩

def selectCV (s : Scene) (b : Band) : ℕ :=
  let t := 1000 * (b.yl+b.gl)
  if 32000*s.h1 ≤ t then 11850000000 else
  if 20000*s.h1 ≤ t then 11500000000 else
  if 10000*s.h1 ≤ t then 11400000000 else
  if 7000*s.h1 ≤ t then 10900000000 else
  if 6000*s.h1 ≤ t then 9800000000 else
  if 4000*s.h1 ≤ t then 8000000000 else
  if 3000*s.h1 ≤ t then 6500000000 else
  if 2200*s.h1 ≤ t then 6000000000 else
  if 1388*s.h1 ≤ t then 5200000000 else 1400000000

def baseline (s : Scene) (b : Band) (cv : ℕ) :=
  divU (2*b.yh) (b.yh+b.gl+2*mulL cv s.h0)

def primeErr (s : Scene) := divU (2*S) (sqrtL (s.pmin*S)) + 2000000
def emptyBand (s : Scene) (b : Band) : Bool :=
  decide (b.yh+b.gh+2*mulU (primeErr s) s.h1 < 2*s.a0) ||
  decide (b.yh+b.gh < 7*s.h0)

def cvLo (s : Scene) (b : Band) (bulk : Bool) :=
  if bulk then 9630000000 else max 10900000000 (selectCV s b)
def cvHi (bulk : Bool) := if bulk then 9630000000 else 11850000000
def upperC (bulk : Bool) := if bulk then 12500000000 else 12600000000
def sigmaLo (s : Scene) (b : Band) (bulk : Bool) :=
  (b.yl+b.gl)/2 + mulL (cvLo s b bulk) s.h0
def sigmaHi (s : Scene) (b : Band) (bulk : Bool) :=
  (b.yh+b.gh+1)/2 + mulU (cvHi bulk) s.h1

def box (s : Scene) (b : Band) (bulk : Bool) : FullPrice.Rect :=
  let cl := cvLo s b bulk
  let ch := cvHi bulk
  let sl := sigmaLo s b bulk
  let sh := sigmaHi s b bulk
  let e := primeErr s
  let L := mulL (cl-e) s.h0 - divUp s.a1 (s.pmin-1)
  let lo := min S (sqrtL (divL s.a0 sh))
  { alphaLo := sqrtL (divL (2*b.yl) (b.yl+b.gh+2*mulU ch s.h1))
    alphaHi := sqrtU (baseline s b cl)
    a1 := divU (mulU (upperC bulk-cl+e+2000000) s.h1 +
           divUp (2*s.a1+2*s.h1) (s.pmin-1)) sl
    a2 := divU (mulU (ch+4000000) s.h1) sl
    lo := lo
    hi := max lo (min S (sqrtU (S-divL L sh)))
    iz := divUp S s.pmin }

def safe (s : Scene) (m : Mesh) (b : Band) (bulk : Bool) : Bool :=
  emptyBand s b || (decide (0 < sigmaLo s b bulk) &&
    decide (0 < sigmaHi s b bulk) && FullPrice.check (box s b bulk) m.inner)

def premium (s : Scene) (m : Mesh) (b : Band) (bulk : Bool) :=
  if emptyBand s b then 0 else FullPrice.correction (box s b bulk) m.inner

def rowOK (s : Scene) (m : Mesh) (i : ℕ) : Bool :=
  let l := point m (i*m.cuts)
  let r := point m ((i+1)*m.cuts)
  (!maybeLocal s m l r || safe s m (directBand s l r) false) &&
  (!maybeBulk s m l r || safe s m (commonBand s m l r) true)

def fee (s : Scene) (m : Mesh) (i j : ℕ) : ℕ :=
  let l := point m (i*m.cuts)
  let r := point m ((i+1)*m.cuts)
  let x := point m j
  let y := point m (j+1)
  let d := directBand s x y
  max (if maybeLocal s m x y then
      baseline s d (selectCV s d) + premium s m (directBand s l r) false else 0)
    (if maybeBulk s m x y then
      baseline s (commonBand s m x y) 9630000000 + premium s m (commonBand s m l r) true else 0)

def amount (s : Scene) (m : Mesh) (i j : ℕ) :=
  mulU (point m (j+1) - point m j) (divU (fee s m i j) (point m j))
def rowTotal (s : Scene) (m : Mesh) (i : ℕ) :=
  ((List.range m.cuts).map (fun j ↦ amount s m i (i*m.cuts+j))).sum

def total (s : Scene) (m : Mesh) :=
  ((List.range m.rows).map (rowTotal s m)).sum
def check (s : Scene) (m : Mesh) : Bool :=
  validMesh s m && (List.range m.rows).all (rowOK s m) && decide (total s m ≤ micro s.ceiling)

end Ptwo.High
