import Ptwo.Defs

/-!
# Finite Selberg minimization

The public dual uses unnormalized multipliers. All its terms make
sense at J_q = 0. An inactive prime then has an automatic primal
constraint and admits a zero optimal multiplier.
-/

noncomputable section
open Finset
namespace Ptwo.Gram

structure Data (S Q : Finset ℕ) (g : ℕ → ℝ) : Prop where
  one : 1 ∈ S
  pos : ∀ d ∈ S, 0 < g d
  prime : ∀ q ∈ Q, Nat.Prime q

def G (S : Finset ℕ) (g : ℕ → ℝ) := ∑ d ∈ S, g d

def J (S : Finset ℕ) (g : ℕ → ℝ) (q : ℕ) : ℝ :=
  q * ∑ d ∈ S with q ∣ d, g d

def Hpair (S : Finset ℕ) (g : ℕ → ℝ) (q v : ℕ) : ℝ :=
  q * (v:ℝ) * ∑ d ∈ S with q*v ∣ d, g d

def obj (S : Finset ℕ) (g y : ℕ → ℝ) := ∑ d ∈ S, y d ^ 2 / g d

def Feasible (S Q : Finset ℕ) (A : ℝ) (y : ℕ → ℝ) : Prop :=
  base S y = A ∧ ∀ q ∈ Q, min A (Real.sqrt (Real.log q)) ≤ onePrime S y q

def Positive (Q : Finset ℕ) (a : ℕ → ℝ) : Prop := ∀ q ∈ Q, 0 ≤ a q

def penalty (A : ℝ) (q : ℕ) := max (A - Real.sqrt (Real.log q)) 0

def delta (S : Finset ℕ) (g : ℕ → ℝ) (A : ℝ) (q : ℕ) :=
  A * J S g q / G S g - penalty A q

def dual (S Q : Finset ℕ) (g : ℕ → ℝ) (A : ℝ) (a : ℕ → ℝ) :=
  2 * (∑ q ∈ Q, delta S g A q * a q) -
  (∑ q ∈ Q, q * J S g q * a q ^ 2) +
  (∑ q ∈ Q, J S g q * a q)^2 / G S g -
  ∑ q ∈ Q, ∑ v ∈ Q with v ≠ q, Hpair S g q v * a q * a v

def indicator (q d : ℕ) : ℝ := if q ∣ d then q else 0

def feature (S : Finset ℕ) (g : ℕ → ℝ) (q d : ℕ) := J S g q / G S g - indicator q d

def vector (S Q : Finset ℕ) (g a : ℕ → ℝ) (d : ℕ) :=
  ∑ q ∈ Q, a q * feature S g q d

def pairing (S : Finset ℕ) (g f h : ℕ → ℝ) :=
  ∑ d ∈ S, g d * f d * h d

def linear (S Q : Finset ℕ) (g : ℕ → ℝ) (A : ℝ) (a : ℕ → ℝ) :=
  ∑ q ∈ Q, delta S g A q * a q

def quad (S Q : Finset ℕ) (g a : ℕ → ℝ) :=
  pairing S g (vector S Q g a) (vector S Q g a)

def functional (S Q : Finset ℕ) (g : ℕ → ℝ) (A : ℝ) (a : ℕ → ℝ) :=
  2 * linear S Q g A a - quad S Q g a

def primal (S Q : Finset ℕ) (g : ℕ → ℝ) (A : ℝ) (a : ℕ → ℝ) (d : ℕ) :=
  g d * (A / G S g + vector S Q g a d)

def moment (S Q : Finset ℕ) (g a : ℕ → ℝ) := ∑ q ∈ Q, J S g q * a q

def Maximizes (S Q : Finset ℕ) (g : ℕ → ℝ) (A : ℝ) (a : ℕ → ℝ) : Prop :=
  Positive Q a ∧ ∀ b, Positive Q b → functional S Q g A b ≤ functional S Q g A a

end Ptwo.Gram
