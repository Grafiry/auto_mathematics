import SqrtBound.VDGeometry
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow

/-! All differentiability and size hypotheses of the transform are verified
for the reciprocal phase and the rescaled smooth window. -/

noncomputable section
open scoped ContDiff
namespace RootSieve.VD
variable {M F Y a b t : ℝ}

lemma deriv_phase (Y : ℝ) (ht : 0 < t) : HasDerivAt (phase Y) (grad Y t) t := by
  convert! (hasDerivAt_const t Y).fun_div (hasDerivAt_id' t) ht.ne' using 1
  simp [grad, neg_div]

lemma deriv_grad (Y : ℝ) (ht : 0 < t) : HasDerivAt (grad Y) (hess Y t) t := by
  convert! ((hasDerivAt_const t Y).fun_div (hasDerivAt_pow 2 t) (by positivity)).neg using 1
  norm_num [hess]
  field_simp

lemma deriv_hess (Y : ℝ) (ht : 0 < t) : HasDerivAt (hess Y) (third Y t) t := by
  convert! (hasDerivAt_const t (2*Y)).fun_div (hasDerivAt_pow 3 t) (by positivity) using 1
  norm_num [third]
  field_simp
  ring

lemma deriv_third (Y : ℝ) (ht : 0 < t) : HasDerivAt (third Y) (fourth Y t) t := by
  convert! ((hasDerivAt_const t (6*Y)).fun_div (hasDerivAt_pow 4 t) (by positivity)).neg using 1
  norm_num [fourth]
  field_simp
  ring

lemma phase_bounds (d : Data M F Y) (hlo : M/8 ≤ t) (hhi : t ≤ 8*M) :
    F ≤ comparison*M^2*hess Y t ∧ M^2*hess Y t ≤ comparison*F ∧
    M^3*|third Y t| ≤ comparison*F ∧ M^4*|fourth Y t| ≤ comparison*F := by
  have hm := d.mp
  have hf := d.fp
  have hy := d.yp
  have ht : 0 < t := by linarith
  have hC : 0 < comparison := by unfold comparison; norm_num
  refine ⟨?_,?_,?_,?_⟩
  · rw [hess, ← mul_div_assoc, le_div_iff₀ (by positivity)]
    calc
      _ ≤ F*(8*M)^3 := by gcongr
      _ ≤ comparison*M^2 * (2*(M*F/8)) := by
        unfold comparison
        field_simp
        norm_num
      _ ≤ _ := by gcongr; exact d.lo
  · rw [hess, ← mul_div_assoc, div_le_iff₀ (by positivity)]
    calc
      _ ≤ M^2 * (2*(32*M*F)) := by gcongr; exact d.hi
      _ ≤ comparison*F*(M/8)^3 := by unfold comparison; field_simp; norm_num
      _ ≤ _ := by gcongr
  · rw [third, abs_neg, abs_of_pos (by positivity : 0 < 6*Y/t^4), ← mul_div_assoc,
      div_le_iff₀ (by positivity)]
    calc
      _ ≤ M^3 * (6*(32*M*F)) := by gcongr; exact d.hi
      _ ≤ comparison*F*(M/8)^4 := by unfold comparison; field_simp; norm_num
      _ ≤ _ := by gcongr
  · rw [fourth, abs_of_pos (by positivity : 0 < 24*Y/t^5), ← mul_div_assoc,
      div_le_iff₀ (by positivity)]
    calc
      _ ≤ M^4 * (24*(32*M*F)) := by gcongr; exact d.hi
      _ ≤ comparison*F*(M/8)^5 := by unfold comparison; field_simp; norm_num
      _ ≤ _ := by gcongr

theorem phase_ok (d : Data M F Y) (s : Span M a b) :
    Phase a b comparison M F (phase Y) (grad Y) (hess Y) (third Y) (fourth Y) := by
  have hpos : ∀ x ∈ Set.Icc a b, 0 < x := fun _ hx ↦ (s.ap d.mp).trans_le hx.1
  have hb := fun x (hx : x ∈ Set.Icc a b) ↦
    phase_bounds d (s.a₀.trans hx.1) (hx.2.trans s.b₁)
  refine ⟨fun x hx ↦ deriv_phase Y (hpos x hx), fun x hx ↦ deriv_grad Y (hpos x hx),
    fun x hx ↦ deriv_hess Y (hpos x hx), fun x hx ↦ deriv_third Y (hpos x hx),
    ?_, fun x hx ↦ (hb x hx).1, fun x hx ↦ (hb x hx).2.1,
    fun x hx ↦ (hb x hx).2.2.1, fun x hx ↦ (hb x hx).2.2.2⟩
  exact continuousOn_const.div (continuousOn_id.pow 5)
    (fun x hx ↦ pow_ne_zero _ (hpos x hx).ne')

def amp₁ (ψ : ℝ → ℝ) (M t : ℝ) : ℝ := deriv ψ (t/M) / M
def amp₂ (ψ : ℝ → ℝ) (M t : ℝ) : ℝ := deriv (deriv ψ) (t/M) / M^2

private lemma deriv_amp {ψ : ℝ → ℝ} (hψ : Differentiable ℝ ψ) (M t : ℝ) :
    HasDerivAt (amp ψ M) (amp₁ ψ M t) t := by
  convert! (hψ (t/M)).hasDerivAt.comp t ((hasDerivAt_id' t).div_const M) using 1
  unfold amp₁
  ring

private lemma deriv_amp₁ {ψ : ℝ → ℝ} (hψ : Differentiable ℝ (deriv ψ)) (M t : ℝ) :
    HasDerivAt (amp₁ ψ M) (amp₂ ψ M t) t := by
  convert! (deriv_amp hψ M t).div_const M using 1
  unfold amp₂ amp₁
  ring

private lemma uniform_three {ψ : ℝ → ℝ} (h : ContDiff ℝ ∞ ψ) :
    ∃ U : ℝ, 0 < U ∧ ∀ x ∈ Set.Icc (0:ℝ) 8,
      |ψ x| ≤ U ∧ |deriv ψ x| ≤ U ∧ |deriv (deriv ψ) x| ≤ U := by
  have h' := (contDiff_infty_iff_deriv.mp h).2
  have h'' := (contDiff_infty_iff_deriv.mp h').2
  have hI : IsCompact (Set.Icc (0:ℝ) 8) := isCompact_Icc
  obtain ⟨A,hA⟩ := hI.exists_bound_of_continuousOn h.continuous.continuousOn
  obtain ⟨B,hB⟩ := hI.exists_bound_of_continuousOn h'.continuous.continuousOn
  obtain ⟨D,hD⟩ := hI.exists_bound_of_continuousOn h''.continuous.continuousOn
  refine ⟨1+|A|+|B|+|D|, by positivity, ?_⟩
  intro x hx
  have ha : |ψ x| ≤ |A| := (Real.norm_eq_abs _).symm.trans_le ((hA x hx).trans (le_abs_self _))
  have hb : |deriv ψ x| ≤ |B| :=
    (Real.norm_eq_abs _).symm.trans_le ((hB x hx).trans (le_abs_self _))
  have hd : |deriv (deriv ψ) x| ≤ |D| :=
    (Real.norm_eq_abs _).symm.trans_le ((hD x hx).trans (le_abs_self _))
  exact ⟨by linarith [abs_nonneg B,abs_nonneg D], by linarith [abs_nonneg A,abs_nonneg D],
    by linarith [abs_nonneg A,abs_nonneg B]⟩

/-- The amplitude scale is fixed before choosing M and either endpoint. -/
theorem amplitude_ok {ψ : ℝ → ℝ} (h : ContDiff ℝ ∞ ψ) :
    ∃ U : ℝ, 0 < U ∧ ∀ M a b : ℝ, 0 < M → Span M a b →
      Amplitude a b M U (amp ψ M) (amp₁ ψ M) (amp₂ ψ M) := by
  obtain ⟨U,hU,hbound⟩ := uniform_three h
  obtain ⟨hd,h'⟩ := contDiff_infty_iff_deriv.mp h
  obtain ⟨hd',h''⟩ := contDiff_infty_iff_deriv.mp h'
  refine ⟨U,hU,?_⟩
  intro M a b hm s
  have hi : ∀ x ∈ Set.Icc a b, x/M ∈ Set.Icc (0:ℝ) 8 :=
    fun x hx ↦ ⟨div_nonneg ((s.ap hm).le.trans hx.1) hm.le,
      (div_le_iff₀ hm).mpr (hx.2.trans s.b₁)⟩
  refine ⟨fun t _ ↦ deriv_amp hd M t, fun t _ ↦ deriv_amp₁ hd' M t, ?_,
    fun t ht ↦ (hbound _ (hi t ht)).1, ?_, ?_⟩
  · exact (h''.continuous.comp (continuous_id.div_const M)).div_const (M^2) |>.continuousOn
  · intro t ht
    rw [amp₁, abs_div, abs_of_pos hm, mul_div_cancel₀ _ hm.ne']
    exact (hbound _ (hi t ht)).2.1
  · intro t ht
    rw [amp₂, abs_div, abs_of_pos (sq_pos_of_pos hm), mul_div_cancel₀ _ (sq_pos_of_pos hm).ne']
    exact (hbound _ (hi t ht)).2.2

end RootSieve.VD
