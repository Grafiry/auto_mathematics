import Ptwo.FullPriceMatrix

/-!
# Two explicit quadratic integrals controlling a row

For the lower integral only the interval ending at √v is needed,
where the certified nonnegative v may be smaller than the true
positive-part cutoff.
-/

noncomputable section
open Real MeasureTheory
namespace Ptwo.FullPrice

def plus (a z : ℝ) := 2*(1+a-z^2)
def minus (t z : ℝ) := 2*max (t-z^2) 0
def rowFn (a t u z : ℝ) := plus a z - minus t z/u

def posArea (l a : ℝ) := (4+2*l^3)/3 + 2*(1-l)*a - 2*l
def negArea (l v : ℝ) := (4*v*Real.sqrt v+2*l^3)/3 - 2*v*l

theorem plus_cont (a : ℝ) : Continuous (plus a) := by unfold plus; fun_prop
theorem minus_cont (t : ℝ) : Continuous (minus t) := by unfold minus; fun_prop
theorem rowFn_cont (a t u : ℝ) : Continuous (rowFn a t u) :=
  (plus_cont a).sub ((minus_cont t).div_const u)

theorem minus_nonneg (t z : ℝ) : 0 ≤ minus t z :=
  mul_nonneg (by norm_num) (le_max_right _ _)

theorem rowFn_nonneg {a t u z : ℝ} (ha : 0 ≤ a) (ht : t ≤ 1)
    (htu : t ≤ u) (hu : 0 < u) (hz : z^2 ≤ 1) : 0 ≤ rowFn a t u z := by
  have hl : max (t-z^2) 0 ≤ u * (1+a-z^2) := by
    refine max_le ?_ (mul_nonneg hu.le (by linarith))
    have h₁ := mul_le_mul_of_nonneg_right htu (sub_nonneg.mpr hz)
    have h₂ := mul_le_mul_of_nonneg_right ht (sq_nonneg z)
    linarith only [h₁,h₂,mul_nonneg hu.le ha]
  rw [rowFn,plus,minus,sub_nonneg,div_le_iff₀ hu]
  linarith only [hl]

theorem integral_quad (a b v : ℝ) :
    (∫ z in a..b, 2*(v-z^2)) = (2*v*b-2*b^3/3) - (2*v*a-2*a^3/3) := by
  have hd (x : ℝ) : HasDerivAt (fun z => 2*v*z-2*z^3/3) (2*(v-x^2)) x := by
    have h := ((hasDerivAt_id' x).const_mul (2*v)).sub
      (((hasDerivAt_pow 3 x).const_mul 2).div_const 3)
    norm_num at h
    convert! h using 1
    ring
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    ((show Continuous (fun z : ℝ => 2*(v-z^2)) by fun_prop).intervalIntegrable _ _)

theorem integral_plus (l a : ℝ) : (∫ z in l..1, plus a z) = posArea l a := by
  unfold plus posArea
  rw [integral_quad]
  ring

theorem integral_minus {l v t : ℝ} (hv : l^2 ≤ v) (ht : v ≤ t) (hu : t ≤ 1) :
    negArea l v ≤ ∫ z in l..1, minus t z := by
  have h₀ := (sq_nonneg _).trans hv
  have hl : l ≤ Real.sqrt v := le_sqrt_of_sq_le hv
  have hs : Real.sqrt v ≤ 1 := sqrt_le_iff.mpr ⟨zero_le_one,by simpa using ht.trans hu⟩
  calc
    _ = ∫ z in l..Real.sqrt v, 2*(v-z^2) := by
      rw [integral_quad,negArea,show Real.sqrt v ^ 3 = v * Real.sqrt v by
        rw [pow_succ,Real.sq_sqrt h₀]]
      ring
    _ ≤ ∫ z in l..Real.sqrt v, minus t z := by
      refine intervalIntegral.integral_mono_on hl
        ((show Continuous (fun z : ℝ => 2*(v-z^2)) by fun_prop).intervalIntegrable _ _)
        ((minus_cont t).intervalIntegrable _ _) fun z _ => ?_
      exact mul_le_mul_of_nonneg_left
        ((sub_le_sub_right ht _).trans (le_max_left _ _)) (by norm_num)
    _ ≤ _ := intervalIntegral.integral_mono_interval le_rfl hl hs
      (Filter.Eventually.of_forall fun z => minus_nonneg t z)
      ((minus_cont t).intervalIntegrable _ _)

theorem integral_row (l a t u : ℝ) :
    (∫ z in l..1, rowFn a t u z) =
      posArea l a - (∫ z in l..1, minus t z)/u := by
  have h : Continuous (fun z => minus t z/u) := (minus_cont t).div_const u
  unfold rowFn
  rw [intervalIntegral.integral_sub ((plus_cont a).intervalIntegrable _ _)
    (h.intervalIntegrable _ _), integral_plus,intervalIntegral.integral_div]

end Ptwo.FullPrice
