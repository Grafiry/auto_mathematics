import Ptwo.Moment

/-! A delay differential equation for the Schur moment. The proof uses
differentiation under the integral and one exact integral of a derivative. -/
noncomputable section
open MeasureTheory Set Real Filter
open scoped Topology
namespace Ptwo.Moment

def rhs (j : ℝ → ℝ) (x : ℝ) :=
  1.5*moment j x - moment j (x-1) + j (x-1/16)/4 - j (x-1)

variable {ρ : ℝ → ℝ} {x : ℝ} (h : Dickman ρ)
include h

omit h in
private lemma shift {w y : ℝ} (hy : 1 < y) (hw : w ∈ Icc (1/4:ℝ) 1) :
    0 < y-w^2 := by
  have ht := pow_le_pow_left₀ (by linarith [hw.1] : 0 ≤ w) hw.2 2
  linarith only [ht,hy]

lemma shifted_cont (hx : 1 < x) :
    ContinuousOn (fun w => ρ (x-w^2)) (Icc (1/4:ℝ) 1) :=
  h.cont.comp (by fun_prop) (fun _ hw => shift hx hw)

lemma upper_deriv (hx : 1 < x) :
    HasDerivAt (moment (cumulative ρ)) (2*∫ w in (1/4:ℝ)..1, ρ (x-w^2)) x := by
  let μ := volume.restrict (Ioc (1/4:ℝ) 1)
  let f (x w : ℝ) := cumulative ρ (x-w^2)
  let df (x w : ℝ) := ρ (x-w^2)
  have hi (z : ℝ) : Integrable (f z) μ :=
    (cont_integrand h.profile z).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hd : AEStronglyMeasurable (df x) μ :=
    ((shifted_cont h hx).mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have he : ∀ᵐ w ∂μ, w ∈ Icc (1/4:ℝ) 1 :=
    (ae_restrict_mem measurableSet_Ioc).mono (fun _ hw => Ioc_subset_Icc_self hw)
  have h₁ : ∀ᵐ w ∂μ, ∀ z ∈ Ioi (1:ℝ), ‖df z w‖ ≤ 1 := by
    apply he.mono
    intro w hw z hz
    unfold df
    rw [Real.norm_eq_abs,abs_of_nonneg (h.pos _)]
    exact (h.anti (mem_Ici.mpr le_rfl) (shift hz hw).le (shift hz hw).le).trans
      (h.one _ ⟨le_rfl,zero_le_one⟩).le
  have h₂ : ∀ᵐ w ∂μ, ∀ z ∈ Ioi (1:ℝ), HasDerivAt (fun y => f y w) (df z w) z := by
    apply he.mono
    intro w hw y hy
    have hj := (h.jder (shift hy hw)).comp y ((hasDerivAt_id' y).sub_const (w^2))
    simpa only [mul_one,Function.comp_def,f,df] using hj
  have hu : Integrable (fun _ : ℝ => (1:ℝ)) μ :=
    integrableOn_const (by rw [Real.volume_Ioc];simp)
  have hr := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Ioi_mem_nhds hx)
    (F:=f) (F':=df) (bound:=fun _ => (1:ℝ)) (μ:=μ)
    (Eventually.of_forall fun z => (hi z).aestronglyMeasurable) (hi x) hd h₁ hu h₂).2
  unfold moment
  simp only [intervalIntegral.integral_of_le (by norm_num : (1:ℝ)/4 ≤ 1)]
  exact hr.const_mul 2

lemma integrated (hx : 1 < x) :
    x*(2*∫ w in (1/4:ℝ)..1, ρ (x-w^2)) = rhs (cumulative ρ) x := by
  let j := cumulative ρ
  let f (w : ℝ) := w * j (x-w^2)
  let df (w : ℝ) := 3*j (x-w^2) - 2*j (x-1-w^2) - 2*x*ρ (x-w^2)
  have hd : ∀ w ∈ uIcc (1/4:ℝ) 1, HasDerivAt f (df w) w := by
    rw [uIcc_of_le (by norm_num : (1:ℝ)/4 ≤ 1)]
    intro w hw
    have hs := shift hx hw
    have hD := (h.jder hs).comp w (((hasDerivAt_id' w).pow 2).const_sub x)
    have hre : (x-w^2)*ρ (x-w^2) = j (x-w^2) - j (x-1-w^2) := by
      rw [show x-1-w^2 = x-w^2-1 by ring]
      exact h.jrenew hs
    convert! (hasDerivAt_id' w).mul hD using 1
    unfold df j
    simp only [Function.comp_apply]
    unfold j at hre
    norm_num
    linarith only [hre]
  have h₁ : Continuous fun w => 3*j (x-w^2) :=
    continuous_const.mul (cont_integrand h.profile _)
  have h₂ : Continuous fun w => 2*j (x-1-w^2) :=
    continuous_const.mul (cont_integrand h.profile _)
  have h₃ : ContinuousOn (fun w => 2*x*ρ (x-w^2)) (uIcc (1/4:ℝ) 1) := by
    rw [uIcc_of_le (by norm_num : (1:ℝ)/4 ≤ 1)]
    exact continuousOn_const.mul (shifted_cont h hx)
  have h₄ := h₃.intervalIntegrable (μ:=volume)
  have h₅ : IntervalIntegrable (fun w => 3*j (x-w^2) - 2*j (x-1-w^2)) volume (1/4) 1 := (h₁.sub h₂).intervalIntegrable _ _
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (h₅.sub h₄)
  unfold df f at hh
  rw [intervalIntegral.integral_sub h₅ h₄,intervalIntegral.integral_sub
    (h₁.intervalIntegrable _ _) (h₂.intervalIntegrable _ _),intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,one_pow,
    show x-(1/4:ℝ)^2=x-1/16 by ring] at hh
  unfold rhs moment
  unfold j at hh
  linarith only [hh]

lemma ode (hx : 1/16 < x) (hx' : x ≠ 1) :
    HasDerivAt (moment (cumulative ρ)) (rhs (cumulative ρ) x / x) x := by
  have hp : 0 < x := by linarith
  rcases lt_or_gt_of_ne hx' with h₀|h₀
  · have he : rhs (cumulative ρ) x = x*(2*√x-1/2) := by
      rw [rhs, unit h.profile hx.le h₀.le,zero h.profile (by linarith),
        h.jone (by linarith) (by linarith), Dickman.jneg (by linarith)]
      ring
    rw [he, mul_div_cancel_left₀ _ hp.ne']
    exact unit_deriv h.profile hx h₀
  · rw [← integrated h h₀, mul_div_cancel_left₀ _ hp.ne']
    exact upper_deriv h h₀
end Ptwo.Moment
