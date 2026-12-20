import Ptwo.Moment

/-! Monotone ratios allow both entries to be compared at the same
outer endpoint. This saves the discrepancy of two separate extrema. -/
noncomputable section
open Set MeasureTheory
namespace Ptwo.Dickman
variable {ρ : ℝ → ℝ} (h : Dickman ρ) {x y d : ℝ}
include h
theorem step_decreases (hd : 0 ≤ d) :
    AntitoneOn (fun z => cumulative ρ z - cumulative ρ (z-d)) (Ici d) := by
  apply antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun z => ρ z - ρ (z-d)) (convex_Ici d)
  · exact (h.jcont.sub (h.jcont.comp (continuous_id.sub continuous_const))).continuousOn
  · rw [interior_Ici]
    intro z hz
    have hz' : d < z := hz
    have ht := (h.jder (sub_pos.mpr hz')).comp z ((hasDerivAt_id' z).sub_const d)
    rw [mul_one] at ht
    exact ((h.jder (hd.trans_lt hz')).sub ht).hasDerivWithinAt
  · rw [interior_Ici]
    intro z hz
    have hz' : d < z := hz
    exact sub_nonpos.mpr (h.anti (sub_nonneg.mpr hz'.le) (hd.trans hz'.le)
      (sub_le_self _ hd))

theorem lc (hxy : x ≤ y) (hd : 0 ≤ d) :
    cumulative ρ (x-d) * cumulative ρ y ≤ cumulative ρ (y-d) * cumulative ρ x := by
  rcases le_total x d with hx|hx
  · rw [jneg (sub_nonpos.mpr hx),zero_mul]
    exact mul_nonneg (CellMass.j_nonneg h.profile _) (CellMass.j_nonneg h.profile _)
  · have hv : cumulative ρ y - cumulative ρ (y-d) ≤ cumulative ρ x - cumulative ρ (x-d) :=
      h.step_decreases hd hx (hx.trans hxy) hxy
    have hp := sub_nonneg.mpr (h.jmono (sub_le_self y hd))
    have hm := mul_le_mul (h.jmono hxy) hv hp (CellMass.j_nonneg h.profile y)
    linarith only [hm]

theorem pair {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (z : ℝ) :
    cumulative ρ (z-a-b)*cumulative ρ z ≤
      cumulative ρ (z-a)*cumulative ρ (z-b) :=
  (h.lc (sub_le_self z ha) hb).trans_eq (mul_comm _ _)

theorem massRatio {a : ℝ} (ha : 0 ≤ a) (hxy : x ≤ y) :
    moment (cumulative ρ) x * cumulative ρ (y+a) ≤
      moment (cumulative ρ) y * cumulative ρ (x+a) := by
  rw [moment,moment,mul_assoc,mul_assoc (2:ℝ),← intervalIntegral.integral_mul_const,
    ← intervalIntegral.integral_mul_const]
  apply mul_le_mul_of_nonneg_left _ zero_le_two
  apply intervalIntegral.integral_mono_on (by norm_num)
    (((Moment.cont_integrand h.profile _).mul continuous_const).intervalIntegrable _ _)
    (((Moment.cont_integrand h.profile _).mul continuous_const).intervalIntegrable _ _)
  intro w _
  have he := h.lc (show x+a ≤ y+a by linarith) (add_nonneg ha (sq_nonneg w))
  rwa [show x+a-(a+w^2)=x-w^2 by ring,show y+a-(a+w^2)=y-w^2 by ring] at he

theorem massRatioPlus {a c : ℝ} (ha : 0 ≤ a) (hc : 0 < c) (hxy : x ≤ y) :
    moment (cumulative ρ) x / (cumulative ρ (x+a)+c) ≤
      moment (cumulative ρ) y / (cumulative ρ (y+a)+c) := by
  rw [div_le_div_iff₀ (add_pos_of_nonneg_of_pos (CellMass.j_nonneg h.profile _) hc)
    (add_pos_of_nonneg_of_pos (CellMass.j_nonneg h.profile _) hc),mul_add,mul_add]
  exact add_le_add (h.massRatio ha hxy) (mul_le_mul_of_nonneg_right
    (Moment.mono h.profile hxy) hc.le)

theorem massRatioPlain (hx : 0 < cumulative ρ x) (hxy : x ≤ y) :
    moment (cumulative ρ) x / cumulative ρ x ≤ moment (cumulative ρ) y / cumulative ρ y := by
  rw [div_le_div_iff₀ hx (hx.trans_le (h.jmono hxy))]
  simpa using h.massRatio (le_refl 0) hxy
end Ptwo.Dickman
