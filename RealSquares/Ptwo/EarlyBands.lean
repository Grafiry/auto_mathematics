import Ptwo.EarlyCells

/-! A real point inside a marked prime's quantile cell determines a short
enclosure for the left endpoint. The quantile may be slightly displaced
from the actual logarithm in either direction. -/
noncomputable section
open Real Finset
namespace Ptwo.Early
open Calc Fixed Pack

variable {v : Run} {x Z s : ℝ} {p a b l₀ : ℕ} (h : Valid v x Z)

structure Touch (v : Run) (x : ℝ) (p a b : ℕ) (s : ℝ) : Prop where
  cell : s ∈ Set.Icc (l (L x) p) (r (L x) p)
  band : s ∈ Set.Icc (value a) (value b)

namespace Valid
include h

lemma shift_arg (hr : Rosser23) (ha : AxlerProduct) (hp : p ∈ Repeat.marks x Z)
    (hl : value l₀ ≤ l (L x) p) :
    value (mulL l₀ v.low - bias0 v) ≤ log p := by
  have hp₁ := (Repeat.mem_marks.mp hp).1
  apply pos_arg (log_nonneg (by exact_mod_cast hp₁.one_le))
  have h₁ := (mulL_le _ _).trans (mul_le_mul hl h.low (nonneg v.low) (lpos h.hlpos p).le)
  rw [l,div_mul_cancel₀ _ h.hlpos.ne'] at h₁
  linarith only [h₁,h.bias_zero hr ha hp]

lemma init_le (hr : Rosser23) (ha : AxlerProduct) (hp : p ∈ Repeat.marks x Z)
    (hs : Touch v x p a b s) :
    value (Calc.init v a b) ≤ l (L x) p := by
  have ht := h.hlpos
  have h₁ : r (L x) p - l (L x) p ≤ value (gap v) := by
    rw [r,l,← sub_div,div_le_iff₀ ht]
    exact h.gapp (Repeat.mem_marks.mp hp).2.1 (Repeat.mem_marks.mp hp).1
  have ht₀ : value a - value (gap v) ≤ l (L x) p := by
    linarith only [h₁,hs.cell.2,hs.band.1]
  have hv : value (max v.a (a-gap v)) ≤ l (L x) p := by
    rw [value_max,value_sub_max]
    exact max_le (h.prime_start hp) (max_le ht₀ (lpos ht _).le)
  have hp' : 0 < (p:ℝ) := by exact_mod_cast (Repeat.mem_marks.mp hp).1.pos
  have he := neg_exp (h.shift_arg hr ha hp hv)
  rw [Real.exp_neg,Real.exp_log hp'] at he
  have h₂ : s - l (L x) p ≤ s * (p:ℝ)⁻¹ := by
    have hl := prime_gt (Repeat.mem_marks.mp hp).1
    have h₃ : 0 ≤ 1-(p:ℝ)⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ hl.le)
    have h₄ := mul_le_mul_of_nonneg_right hs.cell.2 h₃
    have hw := width (L x) (Repeat.mem_marks.mp hp).1
    rw [div_eq_mul_inv] at hw
    linarith only [h₄,hw]
  have h₃ := h₂.trans ((mul_le_mul hs.band.2 he (by positivity) (nonneg _)).trans
    (le_mulU _ _))
  rw [Calc.init,value_max]
  apply max_le (h.prime_start hp)
  apply pos_arg (lpos ht p).le
  rw [value_min]
  rcases le_total (value (gap v))
      (value (mulU b (negExpHi (mulL (max v.a (a-gap v)) v.low-bias0 v)))) with h₀|h₀
  · rw [min_eq_left h₀];exact ht₀
  · rw [min_eq_right h₀];linarith only [h₃,hs.band.1]

lemma bias_le (hr : Rosser23) (ha : AxlerProduct) (hp : p ∈ Repeat.marks x Z)
    (hl : value l₀ ≤ l (L x) p) (hn : 0 < mulL l₀ v.low) :
    (T p-log p)/T p ≤ value (bias v l₀) := by
  have h₀ : 2 < (p:ℝ) := h.zp.trans_le (Repeat.mem_marks.mp hp).2.1
  have hh := h.p_lower hp
  have he := texp_hi (h.shift_arg hr ha hp hl)
  rw [exp_log (by linarith : 0 < (p:ℝ))] at he
  have hpm := h.hpmin
  have hb := (div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2)
    (by positivity) (sqrt_le_sqrt hh)).trans (two_root v hpm)
  have hlog := (mark_logs hr ha h₀).1
  have hup := (mulL_le _ _).trans (mul_le_mul hl h.low (nonneg v.low) (lpos h.hlpos p).le)
  rw [l,div_mul_cancel₀ _ h.hlpos.ne'] at hup
  unfold bias
  apply le_trans _ (le_divU _ hn)
  apply div_le_div₀ (nonneg _) _ (pos hn) hup
  rw [value_add,v_eps,value_min]
  linarith only [hlog,le_min hb he]

lemma band_bounds (hr : Rosser23) (ha : AxlerProduct) (hp : p ∈ Repeat.marks x Z)
    (hs : Touch v x p a b s) :
    value (Calc.init v a b) ≤ l (L x) p ∧ l (L x) p ≤ value b :=
  ⟨h.init_le hr ha hp hs, hs.cell.1.trans hs.band.2⟩

end Valid
end Ptwo.Early
