import Ptwo.FullDen
import Ptwo.Fixed

/-! Integer arithmetic for the two meshes. Bounds are in units of 10⁻¹⁰. -/

open Ptwo.Fixed
namespace Ptwo.Full.Table

structure Prefix where
  m0 : ℕ
  m1 : ℕ
  m2 : ℕ
  m3 : ℕ
  m6 : ℕ
  m9 : ℕ
  deriving Repr, DecidableEq

def init : Prefix := ⟨0,0,0,0,0,0⟩

def unit (n : ℕ) := S / den n

def push (u : Prefix) (n : ℕ) : Prefix :=
  let z := unit n
  ⟨u.m0+z,u.m1+z*n,u.m2+z*n^2,u.m3+z*n^3,u.m6+z*n^6,u.m9+z*n^9⟩

def step (u : Prefix) (b p : ℕ) : Prefix := if p%b = 0 then push u (p/b) else u

def logLo (e p h : ℕ) := h - (5772156800 + e*6931471808 + (S/(2*p)+1))
def logHi (e p h : ℕ) := h + p + (S/(2*p)+1) - (5772156600 + e*6931471803)

def cubicLo (u : Prefix) (b p : ℕ) :=
  u.m0 + 2048*u.m6*b^6/(5625*p^6) -
    (16*u.m3*b^3/(25*p^3)+1 + (16384*u.m9*b^9/(140625*p^9)+1))

def cubicHi (u : Prefix) (b p : ℕ) :=
  u.m0 + p/b + (74529*u.m6*b^6/(250000*(p+1)^6)+1) -
    273*u.m3*b^3/(500*(p+1)^3)

def halfHi (u : Prefix) (b p : ℕ) :=
  u.m0 + p/b + (u.m2*b^2/(12*(p+1)^2)+1) - u.m1*b/(4*(p+1))

def halfLo (u : Prefix) := 5*u.m0/6

def smallTerm (b p d : ℕ) :=
  unit d * (20*p^3) / (20*p^3 + 31*(b*d)^3)

def smallSum (b p : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => smallSum b p n + smallTerm b p (n+1)

def clow (h : ℕ) : ℕ :=
  if 50000000000 ≤ h then 11400000000
  else if 35000000000 ≤ h then 10900000000
  else if 30000000000 ≤ h then 9800000000
  else 0

def slow (h : ℕ) : ℕ :=
  if 20000000000 ≤ h then 8000000000
  else if 15000000000 ≤ h then 6500000000
  else if 11000000000 ≤ h then 6000000000
  else if 6940000000 ≤ h then 5200000000
  else 1400000000

def pass (u : Prefix) (b e p h : ℕ) : Bool :=
  let lo := logLo e p h
  let hi := logHi e p h
  decide (hi + clow hi ≤ cubicLo u b p) &&
    decide (cubicHi u b p ≤ lo + 12600000000) &&
    decide (halfHi u b p ≤ lo + 12500000000) &&
    (decide (512 ≤ p/b) || decide (hi ≤ halfLo u)) &&
    (decide (21 ≤ p/b) || decide (hi + slow hi ≤ smallSum b p (p/b)))

def audit (b e lo : ℕ) : ℕ → ℕ → ℕ → Prefix → Bool
  | 0, _, _, _ => true
  | n+1, p, h, u =>
    let h' := h + S/p
    let u' := step u b p
    (decide (p < lo) || pass u' b e p h') && audit b e lo n (p+1) h' u'

end Ptwo.Full.Table
