import Ptwo.CellMassDefs
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Analytic estimates for a single prime cell

The logarithmic profile is used deterministically. By its differential
identity the mass gained between a and b is an integral of j((r−s)/s).
Bounding this integrand from below at b and above at a gives a
lossless lower bound and an upper bound with factor p/(p−1).
-/

noncomputable section
open MeasureTheory
open scoped Interval
namespace Ptwo.CellMass

variable {j : ℝ → ℝ} {a b r : ℝ} {p : ℕ}

theorem j_nonneg (hj : Profile j) (r : ℝ) : 0 ≤ j r := by
  rcases le_total r 0 with h|h
  · exact (hj.neg _ h).ge
  · exact (hj.neg 0 le_rfl).symm.trans_le (hj.mono h)

theorem F_cont (hj : Profile j) (a : ℝ) : Continuous (F j a) :=
  continuous_const.mul (hj.cont.comp (continuous_id.div_const a))

theorem F_nonneg (hj : Profile j) (ha : 0 < a) (r : ℝ) : 0 ≤ F j a r :=
  mul_nonneg ha.le (j_nonneg hj _)

theorem F_zero (hj : Profile j) (ha : 0 < a) (hr : r ≤ 0) : F j a r = 0 := by
  rw [F, hj.neg _ (div_nonpos_of_nonpos_of_nonneg hr ha.le), mul_zero]

theorem F_pos (hj : Profile j) (ha : 0 < a) (hr : 0 < r) : 0 < F j a r := by
  have h := div_pos hr ha
  apply mul_pos ha
  rcases le_total (r/a) 1 with hl|hl
  · rwa [hj.unit _ h.le hl]
  · exact zero_lt_one.trans_le ((hj.unit 1 zero_le_one le_rfl).symm.trans_le (hj.mono hl))

theorem F_mono_r (hj : Profile j) (ha : 0 < a) : Monotone (F j a) :=
  fun _ _ h => mul_le_mul_of_nonneg_left (hj.mono (div_le_div_of_nonneg_right h ha.le)) ha.le

theorem F_integral (hj : Profile j) (ha : 0 < a) (hab : a ≤ b) (r : ℝ) :
    F j b r - F j a r = ∫ s in a..b, j ((r-s)/(max a s)) := by
  have hc : Continuous (fun s : ℝ => j ((r-s)/(max a s))) :=
    hj.cont.comp ((continuous_const.sub continuous_id).div
      (continuous_const.max continuous_id) (fun _ => (ha.trans_le (le_max_left _ _)).ne'))
  symm
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=fun s => F j s r) ?_
    (hc.intervalIntegrable a b)
  intro s hs
  rw [Set.uIcc_of_le hab] at hs
  have h := ha.trans_le hs.1
  have hd := hj.dt s r h
  rw [show F j s (r-s) = s*j ((r-s)/s) from rfl, mul_div_cancel_left₀ _ h.ne'] at hd
  rwa [max_eq_right hs.1]

theorem F_mono_t (hj : Profile j) (ha : 0 < a) (hab : a ≤ b) (r : ℝ) :
    F j a r ≤ F j b r := by
  rw [← sub_nonneg, F_integral hj ha hab]
  exact intervalIntegral.integral_nonneg hab fun _ _ => j_nonneg hj _

theorem F_le (hj : Profile j) (ha : 0 < a) (hr : 0 ≤ r) : F j a r ≤ r := by
  have ht := ha.trans_le (le_max_left a r)
  refine (F_mono_t hj ha (le_max_left a r) r).trans_eq ?_
  rw [F, hj.unit _ (div_nonneg hr ht.le) ((div_le_one ht).mpr (le_max_right a r)),
    mul_div_cancel₀ _ ht.ne']

private theorem integrand_mono (hj : Profile j) (ha : 0 < a) (hab : a ≤ b) (r : ℝ) :
    j ((r-b)/b) ≤ j ((r-a)/a) := by
  have hb := ha.trans_le hab
  rcases le_total 0 r with hr|hr
  · apply hj.mono
    rw [sub_div, sub_div, div_self ha.ne', div_self hb.ne']
    exact sub_le_sub_right (div_le_div_of_nonneg_left hr ha hab) _
  · rw [hj.neg _ (div_nonpos_of_nonpos_of_nonneg (by linarith) hb.le)]
    exact j_nonneg hj _

theorem F_gain (hj : Profile j) (ha : 0 < a) (hab : a ≤ b) (r : ℝ) :
    ((b-a)/b) * F j b (r-b) ≤ F j b r - F j a r ∧
    F j b r - F j a r ≤ ((b-a)/a) * F j b (r-a) := by
  have hb := ha.trans_le hab
  have hc : Continuous (fun s : ℝ => j ((r-s)/(max a s))) :=
    hj.cont.comp ((continuous_const.sub continuous_id).div
      (continuous_const.max continuous_id) (fun _ => (ha.trans_le (le_max_left _ _)).ne'))
  rw [F_integral hj ha hab]
  constructor
  · calc
      _ = ∫ _s in a..b, j ((r-b)/b) := by
        rw [intervalIntegral.integral_const, smul_eq_mul, F, ← mul_assoc,
          div_mul_cancel₀ _ hb.ne']
      _ ≤ _ := by
        refine intervalIntegral.integral_mono_on hab (continuous_const.intervalIntegrable _ _)
          (hc.intervalIntegrable _ _) ?_
        intro s hs
        rw [max_eq_right hs.1]
        exact integrand_mono hj (ha.trans_le hs.1) hs.2 r
  · calc
      _ ≤ ∫ _s in a..b, j ((r-a)/a) := by
        refine intervalIntegral.integral_mono_on hab (hc.intervalIntegrable _ _)
          (continuous_const.intervalIntegrable _ _) ?_
        intro s hs
        rw [max_eq_right hs.1]
        exact integrand_mono hj ha hs.1 r
      _ = (b-a)/a * F j a (r-a) := by
        rw [intervalIntegral.integral_const, smul_eq_mul, F, ← mul_assoc,
          div_mul_cancel₀ _ ha.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left (F_mono_t hj ha hab _)
        (div_nonneg (sub_nonneg.mpr hab) ha.le)

theorem cell_gain (hj : Profile j) (hp : p.Prime) (r : ℝ) :
    F j (right p) (r-right p) ≤ p * (F j (right p) r - F j (T p) r) ∧
    p * (F j (right p) r - F j (T p) r) ≤ factor p * F j (right p) (r-T p) := by
  have ht := T_pos p
  have hp' := sub_pos.mpr (prime_gt hp)
  have hpp := zero_lt_one.trans (prime_gt hp)
  have he := F_gain hj ht (right_gt hp).le r
  constructor
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left he.1 hpp.le)
    rw [← mul_assoc, right_diff hp, show (p:ℝ) * (T p/((p:ℝ)-1)/right p) = 1 by
      rw [right,factor]; field_simp, one_mul]
  · refine (mul_le_mul_of_nonneg_left he.2 hpp.le).trans_eq ?_
    rw [← mul_assoc, right_diff hp, show (p:ℝ) * (T p/((p:ℝ)-1)/T p) = factor p by
      rw [factor]; field_simp]

end Ptwo.CellMass
