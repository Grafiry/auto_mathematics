import Ptwo.EarlyFixed

/-! One enclosing rectangle for the normalized conditional moments. -/
noncomputable section
open Finset Real
namespace Ptwo.Early
open Calc Fixed

structure Fit (s : Strip) (z : ℝ) : Prop where
  good : admiss s
  pmin : 0 < s.pmin
  zl : value s.zl ≤ z
  zh : z ≤ value s.zh

namespace Fit
variable {s : Strip} {z w : ℝ} {a b : ℕ} {ρ : ℝ → ℝ} (f : Fit s z) (h : Dickman ρ)
include f

lemma gpos : 0 < value s.g := pos f.good.1
lemma hpos : 0 < value s.h := pos f.good.2.1
lemma dpos : 0 < value s.d := pos f.good.2.2.1
lemma xpos : 0 < value s.x0 := pos f.good.2.2.2.1

omit f in
lemma top_hi : value (s.ratio a) ≤ 1 := by
  unfold Strip.ratio
  rw [value_max,value_min,value_S,v_one]
  exact max_le (by norm_num) (min_le_left _ _)
omit f in
lemma ratio_pos (s : Strip) (a : ℕ) : 0 < s.ratio a := by
  unfold Strip.ratio
  exact lt_of_lt_of_le (by decide : (0:ℕ) < 1) (le_max_left _ _)

include h
lemma g_le : value s.g ≤ cumulative ρ z := (j_values h _).1.trans (h.jmono f.zl)
omit f in
lemma h_le (s : Strip) : value s.h ≤ cumulative ρ (value s.zh) := (j_values h _).1
lemma jp : 0 < cumulative ρ z := f.gpos.trans_le (f.g_le h)

lemma top_lower :
    min 1.5 ((moment (cumulative ρ) z + 1.5*value s.d)/cumulative ρ z)
      ≤ value s.top := by
  rw [Strip.top,value_min,v_moment,value_add,add_div]
  apply min_le_min le_rfl
  apply add_le_add
  · exact (h.massRatioPlain (f.jp h) f.zh).trans
      ((div_le_div₀ (nonneg _) (m_values h _).2 f.hpos (h_le h s)).trans (le_divU _ f.good.2.1))
  · rw [mul_div_assoc]
    apply le_trans _ (le_mulU _ _)
    rw [v_moment]
    exact mul_le_mul_of_nonneg_left
      ((div_le_div_of_nonneg_left (nonneg _) f.gpos (f.g_le h)).trans (le_divU _ f.good.1))
      (by norm_num)

lemma ratio_bound (hwa : value a ≤ w) :
    jUpper (cumulative ρ) z (value s.d) w ≤ value (s.ratio a) := by
  unfold jUpper Strip.ratio
  rw [value_max,value_min,value_S,value_add,add_div]
  apply le_trans _ (le_max_right _ _)
  apply min_le_min le_rfl
  apply add_le_add
  · have h₀ := h.lc f.zh (sq_nonneg w)
    have hj := f.hpos.trans_le (h_le h s)
    have h₁ : cumulative ρ (z-w^2) / cumulative ρ z ≤
        cumulative ρ (value s.zh-w^2) / cumulative ρ (value s.zh) :=
      (div_le_div_iff₀ (f.jp h) hj).mpr h₀
    apply h₁.trans
    apply le_trans _ (le_divU _ f.good.2.1)
    apply div_le_div₀ (nonneg _) _ f.hpos (h_le h s)
    apply le_trans _ (jval_neg h s.zh (mulL a a))
    apply h.jmono
    exact sub_le_sub_left ((mulL_le a a).trans (by
      rw [← sq]; exact pow_le_pow_left₀ (nonneg a) hwa _)) _
  · exact (div_le_div_of_nonneg_left (nonneg _) f.gpos (f.g_le h)).trans
      (le_divU _ f.good.1)

lemma lower_le (hw : 0 ≤ w) (hwb : w ≤ value b) :
    value (s.lower b) ≤
      moment (cumulative ρ) (z-w^2-value s.d)/(cumulative ρ (z-w^2)+value s.d) := by
  let v := s.zl - mulU b b
  have hv₀ : 0 < jH v + s.d := by have := f.good.2.2.1; omega
  rw [Strip.lower]
  apply (divL_le _ hv₀).trans
  by_cases hn : s.zl ≤ mulU b b
  · have hz : v = 0 := Nat.sub_eq_zero_of_le hn
    change value (mL (v-s.d)) / value (jH v+s.d) ≤ _
    rw [hz, Nat.zero_sub, show mL 0 = 0 by rfl, value_zero,zero_div]
    exact div_nonneg (Moment.nonneg h.profile _)
      (add_nonneg (CellMass.j_nonneg h.profile _) f.dpos.le)
  have he : value v ≤ z-w^2 := by
    rw [show v = _ from rfl, value_sub (not_le.mp hn).le]
    apply sub_le_sub f.zl
    exact (pow_le_pow_left₀ hw hwb 2).trans (by rw [sq]; exact le_mulU _ _)
  have hh := h.massRatioPlus f.dpos.le f.dpos (sub_le_sub_right he (value s.d))
  simp only [sub_add_cancel] at hh
  apply le_trans _ hh
  rw [value_add]
  apply div_le_div₀ (Moment.nonneg h.profile _) (mval_sub h v s.d)
    (add_pos_of_nonneg_of_pos (CellMass.j_nonneg h.profile _) f.dpos)
  exact add_le_add (j_values h _).2 le_rfl

lemma eta_bound (ha : 0 < a) (hwa : value a ≤ w) (hwb : w ≤ value b) :
    eta (cumulative ρ) z (value s.d) s.pmin w ≤ value (s.eta a b) := by
  have ha₀ := pos ha
  rw [eta,Strip.eta,value_add]
  apply add_le_add
  · simpa only [value_S] using v_up S f.pmin
  apply le_trans _ (le_divU _ ha)
  exact div_le_div₀ (nonneg _)
    ((sub_le_sub (f.top_lower h) (f.lower_le h (ha₀.le.trans hwa) hwb)).trans (lower_sub _ _))
    ha₀ hwa
end Fit
end Ptwo.Early
