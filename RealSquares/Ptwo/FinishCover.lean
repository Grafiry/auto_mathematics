import Ptwo.FinishData
import Ptwo.Choose

/-! Exact interval coverage for every real log-height and reciprocal
height. The final row has no upper bound on the log-height. -/
noncomputable section
namespace Ptwo.Finish
open Fixed Early.Calc

variable {r : Row} {x Z t : ℝ}

lemma select_from_chain {a : ℕ} {rows : List Row} (h : chain rows a = true)
    (hl : value a ≤ L x) : ∃ r ∈ rows, Fit r x := by
  induction rows generalizing a with
  | nil => simp [chain] at h
  | cons q qs ih =>
    rw [chain,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,decide_eq_true_eq] at h
    have hh := (Fixed.mono h.1).trans hl
    by_cases hq : q.upper = 0 ∨ L x ≤ (q.upper:ℝ)/1000000
    · exact ⟨q,List.mem_cons_self,hh,hq⟩
    · have hn : q.upper ≠ 0 := fun hz ↦ hq (Or.inl hz)
      have hu : (q.upper:ℝ)/1000000 < L x :=
        lt_of_not_ge fun hu ↦ hq (Or.inr hu)
      rw [← High.micro_value] at hu
      obtain ⟨r,hr,hfit⟩ := ih (h.2.resolve_left hn) hu.le
      exact ⟨r,List.mem_cons_of_mem _ hr,hfit⟩

theorem select_row (hl : 21.75 ≤ L x) : ∃ r ∈ rows, Fit r x :=
  select_from_chain covers (by rw [show value 217500000000 = 21.75 by norm_num [value,S]];exact hl)

def endpoint (n : ℕ) : ℝ := n / 1000000

lemma endpoint_mono : Monotone endpoint := by
  intro a b hab
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hab) (by norm_num)

lemma walk_cover (r : Row) (ss : List High.Scene) (n : ℕ)
    (hN : walk r ss n < n) (hlo : endpoint (walk r ss n) ≤ t) (hhi : t ≤ endpoint n) :
    ∃ s ∈ ss, compatible r s = true ∧ endpoint s.lo ≤ t ∧ t ≤ endpoint s.hi := by
  induction ss generalizing n with
  | nil => simp [walk] at hN
  | cons s ss ih =>
    rw [walk] at hN hlo
    by_cases h : compatible r s && decide (n ≤ s.hi)
    · rw [ite_eq_left h] at hN hlo
      rw [Bool.and_eq_true,decide_eq_true_eq] at h
      by_cases hleft : endpoint s.lo ≤ t
      · exact ⟨s,List.mem_cons_self,h.1,hleft, hhi.trans (endpoint_mono h.2)⟩
      have htt : t ≤ endpoint (min n s.lo) := by
        rw [endpoint_mono.map_min]
        exact le_min hhi (lt_of_not_ge hleft).le
      have hn : walk r ss (min n s.lo) < min n s.lo := by
        apply lt_min hN
        exact lt_of_not_ge fun hh ↦ hleft ((endpoint_mono hh).trans hlo)
      obtain ⟨v,hv,hrest⟩ := ih (min n s.lo) hn hlo htt
      exact ⟨v,List.mem_cons_of_mem _ hv,hrest⟩
    · rw [ite_eq_right h] at hN hlo
      obtain ⟨v,hv,hrest⟩ := ih n hN hlo hhi
      exact ⟨v,List.mem_cons_of_mem _ hv,hrest⟩

lemma reciprocal_top (hfit : Fit r x) (hl : 0 < r.run.low) : 1/L x ≤ endpoint (top r) := by
  have he := Fixed.le_ceil (1000000*S) hl
  have hS := scale_pos
  have h₀ : 0 < (r.run.low:ℝ) := by exact_mod_cast hl
  rw [Nat.cast_mul,Nat.cast_ofNat] at he
  refine (one_div_le_one_div_of_le (pos hl) hfit.1).trans ?_
  rw [endpoint,top,le_div_iff₀ (by norm_num : (0:ℝ) < 1000000)]
  exact le_trans (le_of_eq (by rw [value];field_simp)) he

lemma reciprocal_bottom (hfit : Fit r x) (hl : 0 < L x)
    (hb : (if r.upper = 0 then decide (bottom r = 0) else
      decide (bottom r*r.upper ≤ 1000000000000)) = true) :
    endpoint (bottom r) ≤ 1/L x := by
  by_cases h : r.upper = 0
  · rw [ite_eq_left h,decide_eq_true_eq] at hb
    rw [endpoint,hb,Nat.cast_zero,zero_div]
    positivity
  · rw [ite_eq_right h,decide_eq_true_eq] at hb
    have hc : (bottom r:ℝ)*r.upper ≤ 1000000000000 := by exact_mod_cast hb
    rw [endpoint,le_div_iff₀ hl]
    refine le_trans (mul_le_mul_of_nonneg_left (hfit.2.resolve_left h)
      (by positivity : 0 ≤ (bottom r:ℝ)/1000000)) ?_
    linarith

lemma select_scene (hv : Early.Valid r.run x Z) (hfit : Fit r x)
    (ht : highOK r = true) :
    ∃ s ∈ High.scenes, High.Applies s x Z ∧ s.ceiling ≤ r.cap := by
  rw [highOK,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq] at ht
  have hl : 0 < L x := by linarith [hv.hl]
  obtain ⟨s,hs,hcompat,hlow,hhigh⟩ := walk_cover r High.scenes (top r) ht.1.2
    (reciprocal_bottom hfit hl ht.2) (reciprocal_top hfit ht.1.1)
  simp only [compatible,Bool.and_eq_true,decide_eq_true_eq] at hcompat
  obtain ⟨⟨⟨⟨ha,hb⟩,hp⟩,hZ⟩,hC⟩ := hcompat
  refine ⟨s,hs,⟨hv.hx,hv.hl,hlow,hhigh,?_,?_,(Nat.cast_le.mpr hZ).trans hv.Zmin,hp⟩,hC⟩
  · rw [← High.micro_value]
    exact (Fixed.mono ha).trans hv.lo
  · rw [← High.micro_value]
    exact hv.hi.trans (Fixed.mono hb)

theorem high_panel (hh : StrongHigh) (hv : Early.Valid r.run x Z)
    (hfit : Fit r x) (ht : highOK r = true) :
    ∃ (A : ℕ → Finset ℕ) (y : ℕ → ℕ → ℝ),
      (∀ p ∈ below (x+1) \ below (Repeat.cutoff x), High.Permit x Z p (A p) (y p)) ∧
      (∑ p ∈ below (x+1) \ below (Repeat.cutoff x), cost x p (A p) (y p)) ≤
        (r.cap:ℝ) / 1000000 := by
  obtain ⟨s,hs,happ,hc⟩ := select_scene hv hfit ht
  obtain ⟨A,y,hp,hcost⟩ := hh s hs x Z happ
  exact ⟨A,y,hp,hcost.trans (endpoint_mono hc)⟩

end Ptwo.Finish
