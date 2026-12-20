import SqrtBound.VDDerivatives
import SqrtBound.VDError
import SqrtBound.VDStationary

/-! The second transform in the paper, via a general van der Corput theorem. -/
open Finset
open scoped BigOperators
namespace RootSieve
open VD

theorem reciprocalBound_of_vandehey (h : VD.Vandehey12) : ReciprocalBound := by
  intro ψ hψ
  obtain ⟨C,hC,hv⟩ := h comparison (by norm_num [comparison])
  obtain ⟨U,hU,hw⟩ := amplitude_ok hψ.smooth
  have hc0 := zero_lt_one.trans_le hC
  refine ⟨1 + C * U * 3000, le_add_of_nonneg_right (by positivity), ?_⟩
  intro M x c k F hm hx hc hk hf hlo hhi
  let Y : ℝ := x*k/c
  let a := leftEnd M Y
  let b := rightEnd M Y
  have d : Data M F Y := ⟨by exact_mod_cast hm, hf, hlo, hhi⟩
  have s : Span M a b := end_span d.yp d.mp
  have hp := phase_ok d s
  have hg := hw M a b d.mp s
  have ha := s.ap d.mp
  have hb := s.bp d.mp
  have hab := s.ab d.mp
  obtain ⟨hw₁,hw₂⟩ := s.width d.mp
  have htr := hv a b M F U hab d.mp d.fp hU hw₁ hw₂ (phase Y) (grad Y) (hess Y)
    (third Y) (fourth Y) (amp ψ M) (amp₁ ψ M) (amp₂ ψ M) (point Y)
    hp hg (grad_lt d.yp ha hab) (inverse d.yp ha hb)
  have horig : starSum a b (fun t ↦ (amp ψ M t:ℂ) * wave (phase Y t)) = B ψ M x c k :=
    original_star hψ hm s x c k
  have hdual : starSum (grad Y a) (grad Y b) (transformed (phase Y) (hess Y) (amp ψ M)
      (point Y)) = ∑ l ∈ dual (F/M), leading ψ M x c k l :=
    transformed_star ψ hψ hm hx hc hk F a b d s
  rw [horig, hdual] at htr
  have hbe : 0 ≤ bError M F := by
    have hl : 0 ≤ Real.log (2+F) := Real.log_nonneg (by linarith)
    have hfp := d.fp
    unfold bError
    positivity
  refine htr.trans ?_
  calc
    _ ≤ C * U * (3000 * bError M F) :=
      mul_le_mul_of_nonneg_left (error_le d) (by positivity)
    _ ≤ _ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hbe

end RootSieve
