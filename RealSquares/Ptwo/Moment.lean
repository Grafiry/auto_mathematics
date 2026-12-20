import Ptwo.CellMassSharp
import Ptwo.DickmanTail
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! The one-dimensional moment of the Dickman integral corresponding
to the square-root row test. -/
noncomputable section
open MeasureTheory Set Real Filter
open scoped Topology
namespace Ptwo

def moment (j : ℝ → ℝ) (x : ℝ) := 2*∫ w in (1/4:ℝ)..1, j (x-w^2)
namespace Moment
variable {j ρ : ℝ → ℝ} {x y : ℝ}

lemma cont_integrand (h : Profile j) (x : ℝ) : Continuous (fun w => j (x-w^2)) :=
  h.cont.comp (by fun_prop)

lemma mono (h : Profile j) : Monotone (moment j) := by
  intro a b hab
  exact mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on (by norm_num)
    ((cont_integrand h a).intervalIntegrable _ _) ((cont_integrand h b).intervalIntegrable _ _)
    (fun _ _ => h.mono (sub_le_sub_right hab _))) zero_le_two

lemma inc (h : Profile j) (hxy : x ≤ y) :
    moment j y - moment j x ≤ 1.5*(y-x) := by
  rw [moment,moment,← mul_sub,← intervalIntegral.integral_sub
    ((cont_integrand h y).intervalIntegrable _ _) ((cont_integrand h x).intervalIntegrable _ _)]
  calc
    _ ≤ 2*∫ _w in (1/4:ℝ)..1, (y-x) := by
      apply mul_le_mul_of_nonneg_left _ zero_le_two
      apply intervalIntegral.integral_mono_on (by norm_num)
        (((cont_integrand h y).sub (cont_integrand h x)).intervalIntegrable _ _)
        intervalIntegrable_const
      intro w _
      have hh := CellMass.F_lipschitz h zero_lt_one (sub_le_sub_right hxy (w^2))
      simpa [F] using hh
    _ = _ := by rw [intervalIntegral.integral_const,smul_eq_mul]; ring

lemma cont (h : Profile j) : Continuous (moment j) := by
  suffices LipschitzWith 2 (moment j) from this.continuous
  rw [lipschitzWith_iff_dist_le_mul]
  intro a b
  simp only [Real.dist_eq,NNReal.coe_ofNat]
  rcases le_total a b with hab | hab
  · rw [abs_sub_comm,abs_sub_comm a, abs_of_nonneg (sub_nonneg.mpr (mono h hab)),
      abs_of_nonneg (sub_nonneg.mpr hab)]
    linarith only [inc h hab,hab]
  · rw [abs_of_nonneg (sub_nonneg.mpr (mono h hab)),abs_of_nonneg (sub_nonneg.mpr hab)]
    linarith only [inc h hab,hab]

lemma nonneg (h : Profile j) (x : ℝ) : 0 ≤ moment j x :=
  mul_nonneg zero_le_two (intervalIntegral.integral_nonneg (by norm_num)
    (fun _ _ => CellMass.j_nonneg h _))

lemma upper (h : Profile j) (x : ℝ) : moment j x ≤ 1.5*eg := by
  have h₁ := intervalIntegral.integral_mono_on (by norm_num : (1:ℝ)/4 ≤ 1)
    (g:=fun _ => eg) ((cont_integrand h x).intervalIntegrable _ _ (μ:=volume))
    intervalIntegrable_const (fun _ _ => h.cap _)
  rw [intervalIntegral.integral_const,smul_eq_mul] at h₁
  unfold moment
  linarith only [h₁]

lemma zero (h : Profile j) (hx : x ≤ 1/16) : moment j x = 0 := by
  have he : (∫ w in (1/4:ℝ)..1, j (x-w^2)) = ∫ _w in (1/4:ℝ)..1, (0:ℝ) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le (by norm_num : (1:ℝ)/4 ≤ 1)]
    intro w hw
    apply h.neg
    nlinarith only [hw.1,hx]
  rw [moment,he,intervalIntegral.integral_zero,mul_zero]

lemma unit (h : Profile j) (hx : 1/16 ≤ x) (hu : x ≤ 1) :
    moment j x = (4/3)*x*√x - x/2 + 1/96 := by
  have hx' : 0 ≤ x := by linarith
  have ha : 1/4 ≤ √x := (Real.le_sqrt (by norm_num) hx').mpr (by linarith)
  have hb : √x ≤ 1 := Real.sqrt_le_iff.mpr ⟨zero_le_one,by linarith⟩
  have hh := cont_integrand h x
  have he : (∫ w in (1/4:ℝ)..√x, j (x-w^2)) = ∫ w in (1/4:ℝ)..√x, x-w^2 := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le ha]
    intro w hw
    apply h.unit
    · have he := pow_le_pow_left₀ (by linarith [hw.1] : 0 ≤ w) hw.2 2
      rwa [Real.sq_sqrt hx',← sub_nonneg] at he
    · linarith [sq_nonneg w]
  have he' : (∫ w in √x..1, j (x-w^2)) = ∫ _w in √x..1, (0:ℝ) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hb]
    intro w hw
    apply h.neg
    have he := pow_le_pow_left₀ (sqrt_nonneg x) hw.1 2
    rwa [sq_sqrt hx',← sub_nonpos] at he
  rw [moment,← intervalIntegral.integral_add_adjacent_intervals (b:=√x)
    (hh.intervalIntegrable _ _) (hh.intervalIntegrable _ _),he,he',intervalIntegral.integral_zero,
    intervalIntegral.integral_sub intervalIntegrable_const
      ((show Continuous (fun t : ℝ => t^2) by fun_prop).intervalIntegrable _ _),intervalIntegral.integral_const,
    smul_eq_mul,integral_pow]
  norm_num
  rw [pow_succ (√x) 2,sq_sqrt hx']
  ring

lemma unit_deriv (h : Profile j) (hx : 1/16 < x) (hu : x < 1) :
    HasDerivAt (moment j) (2*√x-1/2) x := by
  have hx' : 0 < x := by linarith
  have hd := ((((hasDerivAt_id' x).const_mul ((4:ℝ)/3)).mul
    (Real.hasDerivAt_sqrt hx'.ne')).sub ((hasDerivAt_id' x).div_const 2)).add_const (1/96)
  have hs := sqrt_pos_of_pos hx'
  apply HasDerivAt.congr_of_eventuallyEq (f := fun t => (4/3)*t*√t-t/2+1/96)
  · convert! hd using 1
    field_simp
    nlinarith [Real.sq_sqrt hx'.le]
  · filter_upwards [Ioo_mem_nhds hx hu] with t ht
    exact unit h ht.1.le ht.2.le
end Moment
end Ptwo
