import Ptwo.HighDrift

/-! A coarse or fine cell encloses every possible offer. Its two
coordinates are the normalized head gap and the extra log-level. -/
noncomputable section
open Finset Real
namespace Ptwo.High
open Fixed

def kind (o : Offer) (bulk : Bool) : Prop :=
  if bulk then 19 ≤ o.r ∧ o.k = 1/2 ∧ o.c = 0.2
  else 0.346 ≤ o.r ∧ o.k = 3 ∧ o.c = rowConst (Real.exp o.r)

structure Encloses (x : ℝ) (b : Band) (bulk : Bool) (o : Offer) : Prop where
  yl : value b.yl ≤ o.gap / L x
  yh : o.gap / L x ≤ value b.yh
  gl : value b.gl ≤ (2*o.r-o.gap)/L x
  gh : (2*o.r-o.gap)/L x ≤ value b.gh
  positive : 0 < o.gap
  shape : kind o bulk

variable {s : Scene} {m : Mesh} {x Z : ℝ} {p l r : ℕ}

lemma slot_normalized (h : Applies s x Z) (hp : p ∈ marks x)
    (h₁ : value (pLo s l) ≤ Real.log p / L x)
    (h₂ : Real.log p / L x ≤ value (pHi s r)) :
    value (pLo s l) < lower x (slot x p) / L x + value (6800*s.hi) ∧
    lower x (slot x p) / L x ≤ value (pHi s r) := by
  have hl := h.lpos
  obtain ⟨hs,hu⟩ := slot_bounds hp
  refine ⟨h₁.trans_lt ?_, (div_le_div_of_nonneg_right hs hl.le).trans h₂⟩
  rw [value_hi,Nat.cast_ofNat,show lower x (slot x p) / L x + 6800 / 10000 * value s.h1 =
    lower x (slot x p) / L x + width * value s.h1 by norm_num [width]]
  calc
    _ < (lower x (slot x p)+width)/L x := (div_lt_div_iff_of_pos_right hl).mpr hu
    _ = lower x (slot x p)/L x + width*(1/L x) := by ring
    _ ≤ _ := add_le_add_right (mul_le_mul_of_nonneg_left h.h_upper width_pos.le) _

lemma gap_bounds {l b : ℝ} (hl : 0 < l) {a c : ℕ}
    (ha : value a ≤ b/l) (hc : b/l ≤ value c) (hc' : c ≤ S) :
    value (S-c) ≤ (l-b)/l ∧ (l-b)/l ≤ value (S-a) := by
  rw [sub_div,div_self hl.ne',value_sub hc',value_S,value_sub_max,value_S]
  exact ⟨sub_le_sub_left hc _,(sub_le_sub_left ha _).trans (le_max_left _ _)⟩

lemma local_case (h : Applies s x Z) (hp : p ∈ marks x)
    (h₁ : value (pLo s l) ≤ Real.log p / L x)
    (h₂ : Real.log p / L x ≤ value (pHi s r))
    (hn : ¬ useBulk m (index x (slot x p))) :
    maybeLocal s m l r = true ∧
      Encloses x (directBand s l r) false (offer x (schedule s m x) p) := by
  have hl := h.lpos
  obtain ⟨hlow,hhi⟩ := slot_normalized h hp h₁ h₂
  constructor
  · rw [maybeLocal,Bool.or_eq_true,decide_eq_true_eq,decide_eq_true_eq]
    by_cases ht : m.first ≤ index x (slot x p)
    · right
      have hne : m.last+1 ≤ index x (slot x p) := by
        exact Nat.succ_le_of_lt (lt_of_not_ge fun he ↦ hn ⟨ht,he⟩)
      exact hne.trans (value_le.mp ((index_lo h _).trans hhi))
    · left
      apply value_lt.mp
      rw [value_add]
      exact hlow.trans (add_lt_add_left
        ((index_hi x _).trans_le (mono (Nat.succ_le_of_lt (lt_of_not_ge ht)))) _)
  · have he := gap_bounds hl h₁ h₂ (min_le_left _ _)
    rw [offer,schedule,ite_eq_right hn]
    have hv : 0 < L x - Real.log p := sub_pos.mpr (mem_marks.mp hp).2.2
    have haux : (2*localRadius (L x) (Real.log p) - (L x-Real.log p)) / L x =
        0.692 * (1/L x) := by unfold localRadius;ring
    refine ⟨he.1,he.2,?_,?_,hv,?_⟩
    · change value (6920*s.lo) ≤ (2*localRadius (L x) (Real.log p)-(L x-Real.log p))/L x
      rw [haux,value_lo]
      norm_num
      simpa only [one_div] using h.h_lower
    · change (2*localRadius (L x) (Real.log p)-(L x-Real.log p))/L x ≤ value (6920*s.hi)
      rw [haux,value_hi]
      norm_num
      simpa only [one_div] using h.h_upper
    · simp only [kind,Bool.false_eq_true,↓reduceIte,single,localRadius]
      simp; linarith

lemma bulk_case (h : Applies s x Z) (hm : validMesh s m = true)
    (hp : p ∈ marks x)
    (h₁ : value (pLo s l) ≤ Real.log p / L x)
    (h₂ : Real.log p / L x ≤ value (pHi s r))
    (hn : useBulk m (index x (slot x p))) :
    maybeBulk s m l r = true ∧
      Encloses x (commonBand s m l r) true (offer x (schedule s m x) p) := by
  have hl := h.lpos
  let j := slot x p
  let n := index x j
  let u := lower x j
  obtain ⟨hlow,hhi⟩ := slot_normalized h hp h₁ h₂
  obtain ⟨hfirst,hlast⟩ := hn
  have hbl : value (bLo s m l) ≤ u/L x := by
    rw [bLo,value_max,value_sub_max]
    exact max_le ((mono hfirst).trans (index_lo h _))
      (max_le (sub_le_iff_le_add.mpr hlow.le)
        (div_nonneg (le_trans (by positivity) (lower_ge _ _)) hl.le))
  have hbh : u/L x ≤ value (bHi s m r) := by
    rw [bHi,value_min]
    exact le_min ((index_hi x j).le.trans (mono (Nat.add_le_add_right hlast _))) hhi
  have hb := gain_bounds s (bucket_ge hbl) (value_le.mp ((index_lo h j).trans hbh))
  refine ⟨by rw [maybeBulk,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq]
             exact ⟨hfirst.trans hlast,value_le.mp (hbl.trans hbh)⟩, ?_⟩
  have hmode : schedule s m x j = some ((L x-u+L x*value (gain s n))/2) := ite_eq_left
    (show useBulk m n from ⟨hfirst,hlast⟩)
  have hvalid := schedule_valid h hm j (mem_image_of_mem _ hp) _ hmode
  have hv : 0 < L x-u := sub_pos.mpr ((slot_bounds hp).1.trans_lt (mem_marks.mp hp).2.2)
  have he := gap_bounds hl hbl hbh ((min_le_right _ _).trans (min_le_left _ _))
  have haux : (2*((L x-u + L x*value (gain s n))/2)-(L x-u))/L x =
      value (gain s n) := by field_simp; ring
  change Encloses _ _ _
    (match schedule s m x j with | none => _ | some r => shared (L x) u r)
  rw [hmode]
  refine ⟨he.1,he.2,?_,?_,hv,?_⟩
  · exact (mono hb.1).trans_eq haux.symm
  · exact haux.trans_le (mono hb.2)
  · exact ⟨hvalid.radius,rfl,rfl⟩

end Ptwo.High
