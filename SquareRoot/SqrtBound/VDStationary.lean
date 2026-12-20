import SqrtBound.VDStars

/-! Exact identification of the two real square roots, phase and amplitude. -/
noncomputable section
open Finset
open scoped BigOperators
namespace RootSieve.VD
variable {M Y l : ℝ}

lemma point_sq (hy : 0 < Y) (hl : 0 < l) : point Y (-l)^2*l = Y := by
  rw [point, neg_neg, Real.sq_sqrt (by positivity), div_mul_cancel₀ _ hl.ne']

lemma stationary_phase (hy : 0 < Y) (hl : 0 < l) :
    phase Y (point Y (-l)) - (-l) * point Y (-l) = 2 * Real.sqrt (Y*l) := by
  let t := point Y (-l)
  have ht : 0 < t := point_pos hy (neg_lt_zero.mpr hl)
  have he : t^2*l = Y := point_sq hy hl
  have hsq : (t*l)^2 = Y*l := by rw [← he]; ring
  have hdiv : Y/t = t*l := by rw [← he]; field_simp
  change Y/t - (-l)*t = _
  rw [← hsq, Real.sqrt_sq (mul_pos ht hl).le, hdiv]
  ring

lemma stationary_amplitude (hy : 0 < Y) (hl : 0 < l) (hm : 0 < M) :
    (Real.sqrt (hess Y (point Y (-l))))⁻¹ =
      Real.sqrt (M/(2*l)) * Real.sqrt (point Y (-l)/M) := by
  let t := point Y (-l)
  have ht : 0 < t := point_pos hy (neg_lt_zero.mpr hl)
  have he : t^2*l = Y := point_sq hy hl
  change (Real.sqrt (hess Y t))⁻¹ = Real.sqrt (M/(2*l)) * Real.sqrt (t/M)
  rw [← Real.sqrt_inv, ← Real.sqrt_mul (by positivity), hess, ← he]
  congr 1
  field_simp

variable {m c k n : ℕ} {x : ℝ}

lemma point_saddle (hm : 0 < m) (hx : 0 < x) (hc : 0 < c) (hk : 0 < k) (hn : 0 < n) :
    point (x*k/c) (-(n:ℝ)) / m = saddle m x c k n := by
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  have hc' : 0 < (c:ℝ) := by exact_mod_cast hc
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  rw [point, neg_neg, saddle]
  calc
    _ = Real.sqrt ((x*k/c/n) / (m:ℝ)^2) := by
      rw [Real.sqrt_div (by positivity) ((m:ℝ)^2), Real.sqrt_sq hm'.le]
    _ = _ := by congr 1; field_simp

lemma reflected_eq_leading (ψ : ℝ → ℝ)
    (hm : 0 < m) (hx : 0 < x) (hc : 0 < c) (hk : 0 < k) (hn : 0 < n) :
    reflected ψ m (x*k/c) n = leading ψ m x c k n := by
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  have hy : 0 < x*k/c := by positivity
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have harg : (x*k/c)*n = x*k*n/c := by ring
  rw [reflected, transformed, amp, leading, radPhase, stationary_phase hy hn', harg,
    div_eq_mul_inv, ← Complex.ofReal_inv, stationary_amplitude hy hn' hm',
    point_saddle hm hx hc hk hn, Complex.ofReal_mul, Complex.ofReal_mul]
  ring

theorem transformed_star (ψ : ℝ → ℝ) (hψ : Window ψ) (hm : 0 < m)
    (hx : 0 < x) (hc : 0 < c) (hk : 0 < k) (F a b : ℝ)
    (d : Data m F (x*k/c)) (s : Span m a b) :
    starSum (grad (x*k/c) a) (grad (x*k/c) b)
      (transformed (phase (x*k/c)) (hess (x*k/c)) (amp ψ m) (point (x*k/c))) =
    ∑ l ∈ dual (F/m), leading ψ m x c k l := by
  rw [reflected_star hψ d s]
  apply sum_congr rfl
  intro l hl
  exact reflected_eq_leading ψ hm hx hc hk (mem_Icc.mp (mem_filter.mp hl).1).1

end RootSieve.VD
