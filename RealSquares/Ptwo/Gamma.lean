import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! An elementary two-sided check for the normalization of the prime cells.
The corrected harmonic sums squeeze the Mathlib Euler–Mascheroni constant. -/
noncomputable section
open Filter Real
open scoped Topology
namespace Ptwo.Gamma

def corr (u x : ℝ) := - (1/2)/x + (1/12)/x^2 - (u/120)/x^4
def slope (u x : ℝ) := (1/2)/x^2 - (1/6)/x^3 + (u/30)/x^5
def step (u x : ℝ) := 1/(x+1) - (log (x+1) - log x) + (corr u (x+1) - corr u x)
def derivStep (u x : ℝ) :=
  (1-u)/(6*x^3*(x+1)^3) - u*(5*x^2+5*x+1)/(30*x^5*(x+1)^5)
def seq (u : ℝ) (n : ℕ) := (harmonic n : ℝ) - log n + corr u n

lemma corr_deriv (u : ℝ) {x : ℝ} (h : 0 < x) :
    HasDerivAt (corr u) (slope u x) x := by
  have h₁ := hasDerivAt_id' x
  have h₂ := (hasDerivAt_const x (-(1/2:ℝ))).div h₁ h.ne'
  have h₃ := (hasDerivAt_const x (1/12:ℝ)).div (h₁.pow 2) (pow_ne_zero 2 h.ne')
  have h₄ := (hasDerivAt_const x (u/120)).div (h₁.pow 4) (pow_ne_zero 4 h.ne')
  rw [show corr u = fun t => (-(1/2:ℝ))/t+(1/12)/t^2-(u/120)/t^4 from rfl]
  convert! (h₂.add h₃).sub h₄ using 1
  unfold slope
  norm_num
  field_simp
  ring

lemma step_deriv (u : ℝ) {x : ℝ} (h : 0 < x) :
    HasDerivAt (step u) (derivStep u x) x := by
  have hx : 0 < x+1 := by positivity
  have h₁ := (hasDerivAt_id' x).add_const (1:ℝ)
  have h₂ := (hasDerivAt_const x (1:ℝ)).div h₁ hx.ne'
  have h₃ := (hasDerivAt_log hx.ne').comp x h₁
  have h₄ := (corr_deriv u hx).comp x h₁
  convert! (h₂.sub (h₃.sub (hasDerivAt_log h.ne'))).add (h₄.sub (corr_deriv u h)) using 1
  unfold derivStep slope
  field_simp
  ring

lemma corr_zero (u : ℝ) : Tendsto (corr u) atTop (𝓝 0) := by
  have ht (a : ℝ) (n : ℕ) (hn : n ≠ 0) :
      Tendsto (fun x : ℝ => a/x^n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop hn)
  unfold corr
  simpa only [ pow_one, zero_add, sub_zero] using
    ((ht (-(1/2)) 1 (by decide)).add (ht (1/12) 2 (by decide))).sub (ht (u/120) 4 (by decide))

lemma step_zero (u : ℝ) : Tendsto (step u) atTop (𝓝 0) := by
  have ht : Tendsto (fun x : ℝ => x+1) atTop atTop := tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_id
  have h₁ : Tendsto (fun x : ℝ => 1/(x+1)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop ht
  unfold step
  simpa only [zero_add,sub_zero,Function.comp_def] using
    (h₁.sub (tendsto_log_comp_add_sub_log 1)).add (((corr_zero u).comp ht).sub (corr_zero u))

lemma seq_limit (u : ℝ) : Tendsto (seq u) atTop (𝓝 eulerMascheroniConstant) := by
  unfold seq
  simpa only [add_zero,Function.comp_def] using
    tendsto_harmonic_sub_log.add ((corr_zero u).comp tendsto_natCast_atTop_atTop)

lemma seq_diff (u : ℝ) (n : ℕ) : seq u (n+1) - seq u n = step u n := by
  unfold seq step
  rw [harmonic_succ]
  push_cast
  ring

lemma step_upper {x : ℝ} (hx : 0 < x) : step 0 x ≤ 0 := by
  have h : MonotoneOn (step 0) (Set.Ioi 0) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := derivStep 0) (convex_Ioi _)
    · exact fun t ht => (step_deriv _ ht).continuousAt.continuousWithinAt
    · exact fun t ht => (step_deriv _ (interior_subset ht)).hasDerivWithinAt
    · intro t ht
      have ht₀ : 0 < t := interior_subset ht
      simp only [derivStep, sub_zero,zero_mul,zero_div]
      positivity
  apply ge_of_tendsto (step_zero 0)
  filter_upwards [eventually_ge_atTop x] with y hy
  exact h hx (hx.trans_le hy) hy

lemma step_lower {x : ℝ} (hx : 0 < x) : 0 ≤ step 1 x := by
  have h : AntitoneOn (step 1) (Set.Ioi 0) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (f' := derivStep 1) (convex_Ioi _)
    · exact fun t ht => (step_deriv _ ht).continuousAt.continuousWithinAt
    · exact fun t ht => (step_deriv _ (interior_subset ht)).hasDerivWithinAt
    · intro t ht
      have ht₀ : 0 < t := interior_subset ht
      simp only [derivStep, sub_self, zero_div,zero_sub, neg_nonpos]
      positivity
  apply le_of_tendsto (step_zero 1)
  filter_upwards [eventually_ge_atTop x] with y hy
  exact h hx (hx.trans_le hy) hy

theorem sandwich {n : ℕ} (hn : 1 ≤ n) :
    seq 1 n ≤ eulerMascheroniConstant ∧ eulerMascheroniConstant ≤ seq 0 n := by
  constructor
  · apply ge_of_tendsto (seq_limit 1)
    filter_upwards [eventually_ge_atTop n] with k hk
    induction k, hk using Nat.le_induction with
    | base => exact le_rfl
    | succ i _ ih =>
      apply ih.trans
      rw [← sub_nonneg,seq_diff]
      apply step_lower
      exact_mod_cast (by omega : 0 < i)
  · apply le_of_tendsto (seq_limit 0)
    filter_upwards [eventually_ge_atTop n] with k hk
    induction k, hk using Nat.le_induction with
    | base => exact le_rfl
    | succ i _ ih =>
      refine le_trans ?_ ih
      rw [← sub_nonpos,seq_diff]
      apply step_upper
      exact_mod_cast (by omega : 0 < i)
end Ptwo.Gamma
