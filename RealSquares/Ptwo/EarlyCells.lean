import Ptwo.EarlyNumeric

/-! The gap preceding a marked prime does not require any estimate on
the distance to the preceding prime. -/
noncomputable section
open Finset Real
namespace Ptwo.Early
open Calc Fixed

lemma width_le {Z W : ℝ} (hZ : 2 < Z) (hW : 0 ≤ W) (h : T Z ≤ (Z-1)*W)
    {q : ℕ} (hq : Z ≤ (q:ℝ)) : T q ≤ ((q:ℝ)-1)*W := by
  induction q with
  | zero => norm_num at hq; linarith
  | succ q ih =>
    push_cast at hq ⊢
    rw [add_sub_cancel_right]
    rcases lt_or_ge (q:ℝ) Z with h₀|h₀
    · have he : below ((q:ℝ)+1) = below Z := by
        ext p
        rw [mem_below,mem_below]
        apply and_congr_left'
        refine ⟨fun hp => ?_, fun hp => hp.trans_le hq⟩
        have : p < q+1 := by exact_mod_cast hp
        exact (Nat.cast_le.mpr (Nat.lt_succ_iff.mp this)).trans_lt h₀
      have hl : T ((q:ℝ)+1) = T Z := by rw [T,T,he]
      rw [hl]
      exact h.trans (mul_le_mul_of_nonneg_right (by linarith only [hq]) hW)
    · have hq₁ : 0 < (q:ℝ) - 1 := by linarith
      by_cases hp : q.Prime
      · rw [next_cell hp,right,factor]
        exact (mul_le_mul_of_nonneg_right (ih h₀) (by positivity : 0 ≤ (q:ℝ)/(q-1))).trans_eq
          (by field_simp)
      · have he : below ((q:ℝ)+1) = below q := by
          ext p
          rw [mem_below,mem_below]
          refine ⟨fun h => ⟨?_,h.2⟩,fun h => ⟨by linarith [h.1],h.2⟩⟩
          have hl : p < q+1 := by exact_mod_cast h.1
          have hn : p ≠ q := fun e => hp (e ▸ h.2)
          exact_mod_cast (by omega : p < q)
        have hu : T ((q:ℝ)+1) = T q := by rw [T,T,he]
        rw [hu]
        exact (ih h₀).trans (mul_le_mul_of_nonneg_right (by linarith) hW)

variable {v : Run} {x Z : ℝ} {q p : ℕ} (h : Valid v x Z)

namespace Valid
include h

lemma zp : 2 < Z := by
  have hh : (37:ℝ) ≤ v.pmin := by exact_mod_cast h.pmin
  linarith only [h.Zmin,hh]
lemma lowpos : 0 < value v.low := by linarith only [h.low21]
lemma lowNat : 0 < v.low := by
  apply value_lt.mp
  rw [value_zero]
  exact h.lowpos
lemma hlpos : 0 < L x := by linarith only [h.hl]
lemma hpmin : 0 < v.pmin := (by decide : 0 < 37).trans_le h.pmin
lemma pmin_gt : 1 < (v.pmin:ℝ) := by exact_mod_cast (by have := h.pmin;omega : 1 < v.pmin)
lemma p3 (hp : p ∈ Repeat.marks x Z) : 3 ≤ p :=
  by exact_mod_cast (h.zp.trans_le (Repeat.mem_marks.mp hp).2.1)
lemma p_lower (hp : p ∈ Repeat.marks x Z) : (v.pmin:ℝ) ≤ p :=
  h.Zmin.trans (Repeat.mem_marks.mp hp).2.1
lemma cut_pos : 2 < Repeat.cutoff x := h.zp.trans_le h.rangeZ
lemma apos : 0 < value v.a := by linarith only [h.a]
lemma end_le (hr : Rosser23) (ha : AxlerProduct) :
    T (Repeat.cutoff x) / L x ≤ value (endPt v) := by
  have hl := h.hlpos
  have he := (mark_logs hr ha h.cut_pos).1
  rw [Repeat.cutoff, log_exp] at he
  rw [endPt,value_add,v_start]
  apply le_trans (b:=0.35 + (0.0002 + 2/√(exp (0.35*L x)))/L x)
  · rw [div_le_iff₀ hl,add_mul,div_mul_cancel₀ _ hl.ne']
    exact he
  apply add_le_add le_rfl
  apply le_trans _ (le_divU _ h.lowNat)
  rw [value_add,v_eps]
  refine div_le_div₀ (by exact add_nonneg (by norm_num) (nonneg _)) ?_ h.lowpos h.low
  apply add_le_add le_rfl
  apply texp_hi
  apply le_trans (mulL_le _ _)
  rw [v_start]
  exact mul_le_mul_of_nonneg_left h.low (by norm_num)
lemma end_ge (hr : Rosser23) (ha : AxlerProduct) :
    0.34999 ≤ T (Repeat.cutoff x) / L x := by
  have h₁ := (mark_logs hr ha h.cut_pos).2
  rw [Repeat.cutoff, log_exp] at h₁
  rw [le_div_iff₀ h.hlpos]
  unfold Repeat.cutoff
  linarith only [h₁,h.hl]

lemma gapp (hq : Z ≤ (q:ℝ)) (hp : q.Prime) :
    right q - T q ≤ value (gap v) * L x := by
  have ht := h.hlpos
  rw [right_diff hp,div_le_iff₀' (sub_pos.mpr (prime_gt hp))]
  apply width_le h.zp (mul_nonneg (nonneg _) ht.le) _ hq
  have h₁ := h.pmin_gt
  have h₂ : value v.amax / ((v.pmin:ℝ)-1) ≤ value (gap v) := by
    have hp := h.pmin
    have hv := v_up v.amax (by omega : 0 < v.pmin-1)
    rwa [Nat.cast_sub (by omega),Nat.cast_one] at hv
  have h₃ := (div_le_iff₀' (sub_pos.mpr h₁)).mp h₂
  exact ((div_le_iff₀ ht).mp h.hi).trans ((mul_le_mul_of_nonneg_right
    (h₃.trans (mul_le_mul_of_nonneg_right (sub_le_sub_right h.Zmin _) (nonneg _))) ht.le).trans_eq
    (by ring))

lemma prime_start (hp : p ∈ Repeat.marks x Z) :
    value v.a ≤ Pack.l (L x) p :=
  h.lo.trans (div_le_div_of_nonneg_right (T_mono (Repeat.mem_marks.mp hp).2.1) h.hlpos.le)

lemma prime_top (hp : p ∈ Repeat.marks x Z) (hr : Rosser23) (ha : AxlerProduct) :
    Pack.r (L x) p ≤ value (endPt v) := by
  obtain ⟨hp,_,hu⟩ := Repeat.mem_marks.mp hp
  exact (div_le_div_of_nonneg_right (right_le_T hp hu) h.hlpos.le).trans (h.end_le hr ha)

lemma bias_zero (hr : Rosser23) (ha : AxlerProduct) (hp : p ∈ Repeat.marks x Z) :
    T p - log p ≤ value (bias0 v) := by
  have hc := h.p_lower hp
  have h₀ : 2 < (p:ℝ) := h.zp.trans_le (Repeat.mem_marks.mp hp).2.1
  rw [bias0,value_add,v_eps]
  have he := (mark_logs hr ha h₀).1
  have hq := h.hpmin
  have hb := (div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2)
    (by positivity) (sqrt_le_sqrt hc)).trans (two_root v hq)
  linarith only [he,hb]

end Valid
end Ptwo.Early
