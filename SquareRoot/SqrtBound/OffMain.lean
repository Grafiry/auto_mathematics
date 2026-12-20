import SqrtBound.OffMass
import SqrtBound.OffScale

/-!
# Main terms from the easy and hard blocks

For v < 0 the elementary upper bound for the root mean gives the
rough estimate. For v ≥ 0 the normalized mean theorem applies. Both
arguments use the same amplitude removal and the same output scale.
-/

noncomputable section
open Finset
namespace RootSieve.Off

variable (s : Frame) {A : Finset Triple} {I : Finset ℕ} {ψ : ℝ → ℝ} {P : ℝ}

theorem rough_identity :
    P * ((s.M:ℝ)/Real.sqrt s.F) * (16*s.C * (128*s.L) * s.H₀^2) =
      2048 * P * (s.C * s.H₀^2 * Real.sqrt s.F) := by
  have hm := s.Mpos
  have hf := Real.sqrt_pos.mpr s.Fpos
  rw [s.L_eq]
  field_simp
  rw [Real.sq_sqrt s.Fpos.le]
  ring

theorem mean_identity :
    P * ((s.M:ℝ)/Real.sqrt s.F) * (Real.sqrt s.F * (s.N:ℝ)^2 * s.T^(-(s.p.η/4))) =
      P * scale s := by
  have hf := Real.sqrt_pos.mpr s.Fpos
  unfold scale
  field_simp

theorem lead_le (hP : 0 ≤ P) (hA : s.Good A)
    (hamp : ∀ V : ℝ, 0 ≤ V →
      (∀ a : ℕ → ℂ, UnitCoeffs a → rootMean s.H s.x s.L A I a ≤ V) →
      leadMean ψ s.M s.H s.x s.L A I ≤ P * ((s.M:ℝ)/Real.sqrt s.F) * V)
    (hmean : 0 ≤ s.p.v → ∀ a : ℕ → ℂ, UnitCoeffs a →
      rootMean s.H s.x s.L A I a ≤ Real.sqrt s.F * (s.N:ℝ)^2 * s.T^(-(s.p.η/4))) :
    leadMean ψ s.M s.H s.x s.L A I ≤ 2048 * P * scale s := by
  rcases lt_or_ge s.p.v 0 with hv|hv
  · have hC := s.Cpos
    have hL := s.Lpos
    refine (hamp (16*s.C * (128*s.L) * s.H₀^2) (by positivity)
      (fun _ ha => trivial_rootMean s hA I ha)).trans ?_
    rw [rough_identity]
    exact mul_le_mul_of_nonneg_left (rough_le s hv) (by positivity)
  · have ht := s.Tpos
    refine (hamp _ (by positivity) (hmean hv)).trans ?_
    rw [mean_identity]
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hP (by norm_num)) (scale_nonneg s)

end RootSieve.Off
