import Ptwo.DickmanDefs
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv

/-! Analytic facts about the Dickman integral. -/
noncomputable section
open Filter MeasureTheory Set
open scoped Topology
namespace Ptwo

/-- Arratia, Barbour, Tavaré (1999), pp. 408–409, (1.1), (2.5) and the
description of their density at θ = 1. Only the classical function is an input. -/
structure Dickman (ρ : ℝ → ℝ) : Prop where
  zero : ∀ x : ℝ, x < 0 → ρ x = 0
  one : ∀ x ∈ Icc (0:ℝ) 1, ρ x = 1
  pos : ∀ x, 0 ≤ ρ x
  cont : ContinuousOn ρ (Ioi 0)
  der : ∀ x : ℝ, 1 < x → HasDerivAt ρ (-ρ (x-1)/x) x
  integrable : Integrable ρ
  mass : ∫ x : ℝ, ρ x = eg
  renewal : ∀ x : ℝ, 1 < x → x * ρ x = ∫ u in x-1..x, ρ u

def DickmanLaw := ∃ ρ, Dickman ρ

def cumulative (ρ : ℝ → ℝ) (x : ℝ) := ∫ u in (0:ℝ)..max x 0, ρ u
namespace Dickman
variable {ρ : ℝ → ℝ} (h : Dickman ρ)
include h
lemma jcont : Continuous (cumulative ρ) :=
  (intervalIntegral.continuous_primitive (f := ρ) (μ := volume)
    (fun _ _ => h.integrable.intervalIntegrable) 0).comp (continuous_id.max continuous_const)

lemma jsub {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    cumulative ρ y - cumulative ρ x = ∫ u in x..y, ρ u := by
  rw [cumulative,cumulative,max_eq_left hx,max_eq_left hy,sub_eq_iff_eq_add',eq_comm]
  exact intervalIntegral.integral_add_adjacent_intervals h.integrable.intervalIntegrable
    h.integrable.intervalIntegrable

lemma jmono : Monotone (cumulative ρ) := by
  intro x y hxy
  have hi := intervalIntegral.integral_nonneg
    (μ := volume) (max_le_max hxy (le_refl (0:ℝ)))
    (fun t _ => h.pos t)
  unfold cumulative
  have he := intervalIntegral.integral_add_adjacent_intervals (a := 0) (b := max x 0)
    (c := max y 0) h.integrable.intervalIntegrable h.integrable.intervalIntegrable
  exact (le_add_of_nonneg_right hi).trans_eq he

omit h in
lemma jneg {x : ℝ} (hx : x ≤ 0) : cumulative ρ x = 0 := by
  simp [cumulative,max_eq_right hx]

lemma jone {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) : cumulative ρ x = x := by
  rw [cumulative, max_eq_left hx]
  calc
    _ = ∫ _t in (0:ℝ)..x, (1:ℝ) := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le hx]
      exact fun t ht => h.one _ ⟨ht.1,ht.2.trans hx'⟩
    _ = _ := by simp

lemma jcap (x : ℝ) : cumulative ρ x ≤ eg := by
  rw [cumulative,intervalIntegral.integral_of_le (le_max_right _ _),← h.mass]
  exact setIntegral_le_integral h.integrable (ae_of_all _ h.pos)

lemma jder {x : ℝ} (hx : 0 < x) : HasDerivAt (cumulative ρ) (ρ x) x := by
  have hu : ContinuousAt ρ x := h.cont.continuousAt (Ioi_mem_nhds hx)
  have ha := intervalIntegral.integral_hasDerivAt_right (a := 0)
    (h.integrable.intervalIntegrable) h.integrable.aestronglyMeasurable.stronglyMeasurableAtFilter hu
  apply ha.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hx] with t ht
  rw [cumulative,max_eq_left (le_of_lt ht)]

lemma jrenew {x : ℝ} (hx : 0 < x) :
    x*ρ x = cumulative ρ x - cumulative ρ (x-1) := by
  rcases le_or_gt x 1 with h₁|h₁
  · rw [h.one x ⟨hx.le,h₁⟩, h.jone hx.le h₁,jneg (by linarith),sub_zero,mul_one]
  · rw [h.jsub (by linarith) hx.le, h.renewal x h₁]

lemma dt {t : ℝ} (ht : 0 < t) (r : ℝ) :
    HasDerivAt (fun v : ℝ => F (cumulative ρ) v r)
      (F (cumulative ρ) t (r-t)/t) t := by
  rcases lt_or_ge 0 r with hr|hr
  · have hu : 0 < r/t := div_pos hr ht
    have hc := (h.jder hu).comp t ((hasDerivAt_const t r).div (hasDerivAt_id' t) ht.ne')
    convert! (hasDerivAt_id' t).mul hc using 1
    rw [F,mul_div_cancel_left₀ _ ht.ne',sub_div,div_self ht.ne']
    have hj := h.jrenew hu
    simp only [Function.comp_apply, mul_one, one_mul,zero_mul, zero_sub]
    rw [show t * (ρ (r/t) * (-r/t^2)) = - (r/t * ρ (r/t)) by field_simp, hj]
    ring
  · rw [F, jneg (div_nonpos_of_nonpos_of_nonneg (by linarith) ht.le),mul_zero,zero_div]
    apply (hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds ht] with y hy
    rw [F, jneg (div_nonpos_of_nonpos_of_nonneg hr (le_of_lt hy)),mul_zero]

theorem profile : Profile (cumulative ρ) :=
  ⟨h.jcont,h.jmono,fun _ => jneg,fun _ => h.jone,h.jcap,fun _ r ht => h.dt ht r⟩
end Dickman
end Ptwo
