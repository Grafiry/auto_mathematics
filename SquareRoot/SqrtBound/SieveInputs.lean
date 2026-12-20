import SqrtBound.Defs
import Mathlib.NumberTheory.Harmonic.EulerMascheroni

/-!
The two literature statements for the passage to primes.  They are propositions,
not declarations of constants with proofs.  See notes/sieve.md for the printed
versions and a list of specializations.
-/

noncomputable section
open Filter
open scoped BigOperators Topology
namespace RootSieve.Sieve

/-- Exactly the primes strictly below the real number `y`. -/
def smallPrimes (y : ℝ) : Finset ℕ := Nat.primesBelow ⌈y⌉₊

lemma mem_smallPrimes {y : ℝ} {p : ℕ} :
    p ∈ smallPrimes y ↔ (p : ℝ) < y ∧ p.Prime := by
  rw [smallPrimes, Nat.mem_primesBelow, Nat.lt_ceil]

def P (y : ℝ) : ℕ := ∏ p ∈ smallPrimes y, p

def invFactor (p : ℕ) : ℝ := (1 - 1 / (p : ℝ))⁻¹

def Q (y : ℝ) : ℝ := ∏ p ∈ smallPrimes y, invFactor p

def gammaExp : ℝ := Real.exp Real.eulerMascheroniConstant

lemma gammaExp_pos : 0 < gammaExp := Real.exp_pos _

/-- Mertens' product theorem in the reciprocal form. The strict endpoint
and the additive bounded error are as in Sariols Quiles, Theorem A.6. -/
def MertensProduct : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ y : ℝ, 2 ≤ y → |Q y - gammaExp * Real.log y| ≤ C

/-- Hypothesis (1) of Iwaniec 1980, all primes and dimension one. -/
def ProductDensity (K : ℝ) : Prop :=
  ∀ w y : ℝ, 2 ≤ w → w < y →
    (∏ p ∈ smallPrimes y \ smallPrimes w, invFactor p) ≤
      Real.log y / Real.log w * (1 + K / Real.log w)

/-- Hypothesis (2) with a constant multiplicative density equal to one. -/
def PowerDensity (L : ℝ) : Prop :=
  ∀ w y : ℝ, 2 ≤ w → w < y →
    (∑ p ∈ smallPrimes y \ smallPrimes w, ∑' a : ℕ, (1 / (p : ℝ)) ^ (a+2)) ≤
      L / Real.log (3*w)

/-- Sifting indicator for a positive integer, with the strict prime cutoff. -/
def sift (y : ℝ) (j : ℕ) : ℝ :=
  if ∀ p ∈ smallPrimes y, ¬ p ∣ j then 1 else 0

def hit (j d : ℕ) : ℝ := if d ∣ j then 1 else 0

def rem (A : Finset ℕ) (X : ℝ) (d : ℕ) : ℝ :=
  (∑ j ∈ A, hit j d) - X / d

/-- Iwaniec (9), with the separate restrictions m ∣ P(y) and n ∣ P(y). -/
def piece (M N y : ℝ) (a b : ℕ → ℝ) (R : ℕ → ℝ) : ℝ :=
  ∑ m ∈ (upto M).filter (· ∣ P y), ∑ n ∈ (upto N).filter (· ∣ P y),
    a m * b n * R (m*n)

def indices (ε : ℝ) : Finset ℕ :=
  Finset.Ico 1 ⌈Real.exp (8 / ε^3)⌉₊

def sieveError (K L ε D : ℝ) : ℝ :=
  ε + (1 / ε^8) * Real.exp (K+L) * (Real.log D) ^ (-(1:ℝ)/3)

/-- Iwaniec 1980, Theorem 1, upper half (7), (9), restricted to all primes,
ω ≡ 1, 0 < s ≤ 3 and finite sets of positive integers.  In particular the
coefficients are fixed *before* choosing the unweighted set and X. -/
def IwaniecUpper : Prop :=
  ∃ C : ℝ, 0 < C ∧
  ∀ K L : ℝ, 1 < K → 1 < L → ProductDensity K → PowerDensity L →
  ∀ ε : ℝ, 0 < ε → ε < 1/3 →
  ∀ M N y : ℝ, 1 < M → 1 < N → 2 ≤ y → y ≤ Real.sqrt (M*N) →
    0 < Real.log (M*N) / Real.log y → Real.log (M*N) / Real.log y ≤ 3 →
    ∃ a b : ℕ → ℕ → ℝ, (∀ l j, |a l j| ≤ 1) ∧ (∀ l j, |b l j| ≤ 1) ∧
      ∀ A : Finset ℕ, (∀ j ∈ A, 0 < j) → ∀ X : ℝ, 0 < X →
        (∑ j ∈ A, sift y j) ≤
          X * (Q y)⁻¹ *
            (2 * gammaExp / (Real.log (M*N) / Real.log y) + C * sieveError K L ε (M*N))
          + ∑ l ∈ indices ε, piece M N y (a l) (b l) (rem A X)

end RootSieve.Sieve
