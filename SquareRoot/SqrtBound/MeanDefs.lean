import SqrtBound.Count

open Filter Finset
namespace RootSieve

/-- Normalized form of the Section 7 bound with the log-power losses absorbed.
The parameters η, δ are fixed before the threshold on T is selected. -/
def MeanBound : Prop :=
  ∀ η : ℝ, 0 < η → η < 1/100 →
    ∀ δ : ℝ, 0 < δ → δ < η/2 →
    ∀ᶠ T : ℝ in atTop, ∀ s : Frame, s.T = T → s.p.η = η → 0 ≤ s.p.v →
      ∀ A : Finset Triple, s.Good A → ∀ I : Finset ℕ, I ⊆ Icc s.K (4*s.K) →
        ∀ a : ℕ → ℂ, UnitCoeffs a →
        rootMean s.H s.x s.L A I a ≤ Real.sqrt s.F * (s.N:ℝ)^2 * T^(-δ)

end RootSieve
