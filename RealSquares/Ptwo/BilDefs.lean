import Ptwo.Defs

/-! Uniform bounds for a common square on a prime block. -/
noncomputable section
open Finset
namespace Ptwo

/-- The argument allows any majorant on the relevant squarefree denominators. -/
def KBound (R K : ℝ) : Prop :=
  ∀ k : ℕ, Squarefree k → (k:ℝ) ≤ R^2 →
    (3:ℝ)^k.primeFactors.card * k ≤ K * k.totient

def bilErrorSq (h P R K : ℝ) : ℝ :=
  12 / Real.log P * (8 * R^2 * K / (h/P)^2 +
    100000 * (R^2 / (h/P))^2 * (Real.sqrt h / P + R^2 * Real.sqrt P / h))

def BilinearBound : Prop :=
  ∀ (x P R K : ℝ) (A S : Finset ℕ) (y : ℕ → ℝ),
    1 ≤ x → 0 < P → 100 ≤ Real.log P → 1 ≤ R → 0 < K → KBound R K →
    (∀ p ∈ A, p.Prime ∧ P ≤ (p:ℝ) ∧ (p:ℝ) ≤ 2*P) →
    (∀ d ∈ S, Squarefree d ∧ (d:ℝ) ≤ R) →
    |(∑ p ∈ A, cost x p S y) - sqNorm S y * ∑ p ∈ A, 1 / (p:ℝ)| ≤
      sqNorm S y * Real.sqrt (bilErrorSq (H x) P R K)

/-- The near-cutoff version used on the unbounded ray. -/
def LocalTight : Prop :=
  ∀ (x : ℝ) (a : ℕ) (R : ℝ) (S : Finset ℕ) (y : ℕ → ℝ),
    1 ≤ x → 1 ≤ a → 1 ≤ R → R^2 ≤ H x/a →
    (∀ d ∈ S, Squarefree d ∧ (d:ℝ) ≤ R) →
      cost x a S y ≤
        (∑ d ∈ S, (d.totient:ℝ) * y d ^ 2 * (1+0.128*((d:ℝ)/R)^2)) / a

end Ptwo
