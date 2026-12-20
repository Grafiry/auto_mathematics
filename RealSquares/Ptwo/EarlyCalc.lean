import Ptwo.MEval
import Ptwo.DickEval
import Ptwo.Fixed
import Ptwo.Tree

/-! Integer arithmetic for a normalized interval of earlier marked primes.
The working unit is 10⁻¹⁰. Only natural arithmetic is needed. -/
namespace Ptwo.Early
namespace Calc
open Fixed

/-- A row is shared by the square-root intervals in the inner integral. -/
structure Strip where
  zl : ℕ
  zh : ℕ
  d : ℕ
  alpha : ℕ
  x0 : ℕ
  pmin : ℕ
  deriving Repr, DecidableEq

def jL (x : ℕ) := DickTable.lo S x
def jH (x : ℕ) := DickTable.hi S x
def mL (x : ℕ) := MTable.lo S x
def mH (x : ℕ) := MTable.hi S x

def Strip.g (s : Strip) := jL s.zl
def Strip.h (s : Strip) := jL s.zh
def Strip.pad (s : Strip) := divU s.d s.g
def Strip.top (s : Strip) :=
  min 15000000000 (divU (mH s.zh) s.h + mulU 15000000000 s.pad)

def Strip.ratio (s : Strip) (a : ℕ) :=
  max 1 (min S (divU (jH (s.zh-mulL a a)) s.h + s.pad))

def Strip.lower (s : Strip) (b : ℕ) :=
  let u := s.zl-mulU b b
  divL (mL (u-s.d)) (jH u + s.d)

def Strip.eta (s : Strip) (a b : ℕ) :=
  divUp S s.pmin + divU (s.top - s.lower b) a
def Strip.delta (s : Strip) (b U : ℕ) :=
  10000060300 - divL (mulL s.alpha (S-U)) b

def fail : ℕ := 1000*S
def price (s : Strip) (a b : ℕ) :=
  let U := s.ratio a
  let e := s.eta a b
  let D := s.delta b U
  if e < S then divUp ((b*b-a*a)*(D*D)) (S*U*(S-e)) else fail

/-- Consecutive integer nodes including both endpoints. -/
def node (a b n i : ℕ) := a + (b-a)*i/n
def inner (s : Strip) (n i : ℕ) :=
  price s (node s.x0 S n i) (node s.x0 S n (i+1))

def sumN (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => sumN f n + f n

def innerSum (s : Strip) (n : ℕ) := sumN (inner s n) n
end Calc
end Ptwo.Early
