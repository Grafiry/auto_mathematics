import SqrtBound.TransformDefs
import Mathlib.Algebra.Order.Round

/-!
The one external parameter for the reciprocal transform. J. Vandehey,
*Error term improvements for van der Corput transforms*, arXiv:1205.0090v1,
Theorem 1.2, equations (1)–(4), pp. 1, 3–4. The phase and amplitude in
this statement are arbitrary real functions. No reciprocal phase or
project-specific estimate is assumed.
-/

noncomputable section
open Finset
open scoped BigOperators
namespace RootSieve.VD

def starWeight (a b t : ℝ) : ℂ := if t = a ∨ t = b then 1/2 else 1

def starSum (a b : ℝ) (u : ℝ → ℂ) : ℂ :=
  ∑ n ∈ Icc ⌈a⌉ ⌊b⌋, starWeight a b n * u n

def distZ (x : ℝ) := |x - (round x:ℝ)|

def edge (M F p : ℝ) : ℝ :=
  if distZ p = 0 then 0 else min (M / Real.sqrt F) (1 / distZ p)

def error (M F p q : ℝ) : ℝ :=
  edge M F p + edge M F q + Real.log (q-p+2) + M/F + F/M^2 + 1

/-- Four continuous derivatives, written explicitly on the closed interval.
The positive scales M and F are the M and T of Theorem 1.2. -/
structure Phase (a b K M F : ℝ) (f f₁ f₂ f₃ f₄ : ℝ → ℝ) : Prop where
  d₁ : ∀ t ∈ Set.Icc a b, HasDerivAt f (f₁ t) t
  d₂ : ∀ t ∈ Set.Icc a b, HasDerivAt f₁ (f₂ t) t
  d₃ : ∀ t ∈ Set.Icc a b, HasDerivAt f₂ (f₃ t) t
  d₄ : ∀ t ∈ Set.Icc a b, HasDerivAt f₃ (f₄ t) t
  c₄ : ContinuousOn f₄ (Set.Icc a b)
  lower : ∀ t ∈ Set.Icc a b, F ≤ K*M^2*f₂ t
  upper : ∀ t ∈ Set.Icc a b, M^2*f₂ t ≤ K*F
  third : ∀ t ∈ Set.Icc a b, M^3*|f₃ t| ≤ K*F
  fourth : ∀ t ∈ Set.Icc a b, M^4*|f₄ t| ≤ K*F

/-- The constants in all three inequalities for g are absorbed into U. -/
structure Amplitude (a b M U : ℝ) (g g₁ g₂ : ℝ → ℝ) : Prop where
  d₁ : ∀ t ∈ Set.Icc a b, HasDerivAt g (g₁ t) t
  d₂ : ∀ t ∈ Set.Icc a b, HasDerivAt g₁ (g₂ t) t
  c₂ : ContinuousOn g₂ (Set.Icc a b)
  value : ∀ t ∈ Set.Icc a b, |g t| ≤ U
  first : ∀ t ∈ Set.Icc a b, M*|g₁ t| ≤ U
  second : ∀ t ∈ Set.Icc a b, M^2*|g₂ t| ≤ U

/-- The function X chooses the unique stationary point for each real slope. -/
def InverseOn (a b : ℝ) (f₁ X : ℝ → ℝ) : Prop :=
  ∀ r ∈ Set.Icc (f₁ a) (f₁ b), X r ∈ Set.Icc a b ∧ f₁ (X r) = r ∧
    ∀ t ∈ Set.Icc a b, f₁ t = r → X r = t

def transformed (f f₂ g X : ℝ → ℝ) (r : ℝ) : ℂ :=
  (g (X r) : ℂ) * wave (f (X r) - r*X r + 1/8) / (Real.sqrt (f₂ (X r)):ℂ)

/-- Theorem 1.2 in a uniform-constant form. All endpoints are real and
both starred sums are over integers. -/
def Vandehey12 : Prop :=
  ∀ K : ℝ, 1 ≤ K → ∃ C : ℝ, 1 ≤ C ∧
    ∀ a b M F U : ℝ, a < b → 0 < M → 0 < F → 0 < U →
      M ≤ K*(b-a) → b-a ≤ K*M →
    ∀ f f₁ f₂ f₃ f₄ g g₁ g₂ X : ℝ → ℝ,
      Phase a b K M F f f₁ f₂ f₃ f₄ → Amplitude a b M U g g₁ g₂ →
      f₁ a < f₁ b → InverseOn a b f₁ X →
      ‖starSum a b (fun t ↦ (g t:ℂ) * wave (f t)) -
        starSum (f₁ a) (f₁ b) (transformed f f₂ g X)‖ ≤
        C * U * error M F (f₁ a) (f₁ b)

end RootSieve.VD
