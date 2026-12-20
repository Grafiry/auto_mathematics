import Ptwo.FullPriceMesh

/-!
# A checked correction for a high marked prime or common block

The elementary term remains y/(r+cv), allowing the outer calculation
to integrate it on a finer grid. Only the correction depends on the
fixed-point rectangle.
-/

noncomputable section
open Real Ptwo.Fixed
namespace Ptwo.FullPrice

theorem certified (hR : Full.RamareAkhilesh) (hr : Rosser23) (ha : AxlerProduct)
    {Z r y k c cv cup : ℝ} {R : Rect} {m : ℕ}
    (hz : 37 ≤ Z) (hy : 0 ≤ y) (hp : Regime r k c cv cup) (hc : Covers R Z r y cv cup)
    (ok : check R m = true) :
    High.Priced Z r y k c (y/(r+cv) + value (correction R m)) := by
  rcases lt_or_ge (exp r) Z with h|h
  · obtain ⟨w,hw,he⟩ := empty_price hR hz hy hp h
    exact ⟨w,hw,he.trans (le_add_of_nonneg_right (nonneg _))⟩
  have h₃ : 3 ≤ r := exp_le_exp.mp (Full.Table.exp_three.le.trans
    ((by norm_num : (21:ℝ) ≤ 37).trans (hz.trans h)))
  let s : Model := ⟨R,Z,r,y,k,c,cv,cup,hR,hr,ha,hz,hy,hp,hc,h₃⟩
  exact s.priced (checked_of ok)

end Ptwo.FullPrice
