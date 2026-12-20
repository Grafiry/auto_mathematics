import Ptwo.HighRoot
import Ptwo.FullPrice

/-! Convert one outer-panel test to a bound on the actual optimizer. -/
noncomputable section
open Finset Real
namespace Ptwo.High
open Fixed FullPrice
variable {s : Scene} {m : Mesh} {x Z : ℝ} {b f : Band} {u : Bool} {o : Offer}

lemma premium_bound (hR : Full.RamareAkhilesh) (hrs : Rosser23) (hax : AxlerProduct)
    (h : Applies s x Z) (he : Encloses x b u o) (hs : safe s m b u = true) :
    quote Z o ≤ o.gap/(o.r+shift o u) + value (premium s m b u) := by
  rcases lt_or_ge (Real.exp o.r) Z with hlt|hr
  · have hpr := FullPrice.empty_price hR h.z37 he.positive.le he.regime hlt
    exact (quote_bound he.rc.1 he.rc.2 hpr).trans (le_add_of_nonneg_right (nonneg _))
  have hemp := active_false_empty hrs hax h he hr
  simp only [safe,hemp,Bool.false_or,Bool.and_eq_true,decide_eq_true_eq] at hs
  obtain ⟨⟨hlo,hhi⟩,hk⟩ := hs
  have hc := covers h he hr hlo hhi
  have hp := FullPrice.certified hR hrs hax h.z37 he.positive.le he.regime hc hk
  rw [premium,ite_eq_right (by simp [hemp])]
  exact quote_bound he.rc.1 he.rc.2 hp

lemma quote_cell (hR : Full.RamareAkhilesh) (hrs : Rosser23) (hax : AxlerProduct)
    (h : Applies s x Z) (he : Encloses x b u o) (hf : Encloses x f u o)
    (hs : safe s m b u = true) :
    quote Z o ≤ value (baseline s f (baseCode s f u)+premium s m b u) := by
  rw [value_add]
  exact (premium_bound hR hrs hax h he hs).trans
    (add_le_add_left (ratio_le_baseline h hf (baseCode_le h hf)) _)

set_option maxHeartbeats 600000 in
lemma fee_bound (hR : Full.RamareAkhilesh) (hrs : Rosser23) (hax : AxlerProduct)
    (h : Applies s x Z) (hm : validMesh s m = true) {p i j : ℕ} {t : ℝ}
    (hp : p ∈ marks x) (ht : t ∈ cell x p) (hk : rowOK s m i = true)
    (hcoarse : value (point m (i*m.cuts)) ≤ t ∧ t ≤ value (point m ((i+1)*m.cuts)))
    (hfine : value (point m j) ≤ t ∧ t ≤ value (point m (j+1))) :
    quote Z (offer x (schedule s m x) p) ≤ value (fee s m i j) := by
  have ha := p_range hrs hax h hp ht hcoarse.1 hcoarse.2
  have hb := p_range hrs hax h hp ht hfine.1 hfine.2
  simp only [rowOK,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true'] at hk
  unfold fee
  dsimp only
  rw [value_max]
  by_cases huse : useBulk m (index x (slot x p))
  · obtain ⟨ho,he⟩ := bulk_case h hm hp ha.1 ha.2 huse
    obtain ⟨ho',hf⟩ := bulk_case h hm hp hb.1 hb.2 huse
    have hsafe := hk.2.resolve_left (by simp [ho])
    refine le_max_of_le_right ?_
    rw [ite_eq_left ho']
    simpa only [baseCode,↓reduceIte] using quote_cell hR hrs hax h he hf hsafe
  · obtain ⟨ho,he⟩ := local_case h hp ha.1 ha.2 huse
    obtain ⟨ho',hf⟩ := local_case h hp hb.1 hb.2 huse
    have hsafe := hk.1.resolve_left (by simp [ho])
    refine le_max_of_le_left ?_
    rw [ite_eq_left ho']
    simpa only [baseCode,Bool.false_eq_true,↓reduceIte] using quote_cell hR hrs hax h he hf hsafe

end Ptwo.High
