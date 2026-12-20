import Ptwo.FullNumeric
import Ptwo.FullEntries
import Ptwo.FullTable
import Ptwo.FullPriceDefs

/-! The full-support price envelopes, including all shifted arguments. -/

noncomputable section
open Real
namespace Ptwo.Full

variable {r s k c cv cup : ℝ}

theorem low_640 (ha : RamareAkhilesh) (hr : 0 ≤ r) :
    r + Table.cLower r ≤ F 3 0.64 r := by
  rcases lt_or_ge (exp r) 32768 with h|h
  · exact (Table.all_small hr h).cLo
  · refine le_trans ?_ (cubic_640 ha h)
    unfold Table.cLower
    split_ifs <;> linarith

theorem high_546 (ha : RamareAkhilesh) (hr : 0 ≤ r) : F 3 0.546 r ≤ r+1.26 := by
  rcases lt_or_ge r 10 with h|h
  · exact (Table.all_small hr ((exp_lt_exp.mpr h).trans exp_ten)).cHi
  · linarith only [(cubic_ten ha h).2]

theorem cubic_shift (ha : RamareAkhilesh) (hc : 0.546 ≤ c) (hc' : c ≤ 0.64) (hs : 0 ≤ s) :
    s ≤ F 3 c s ∧ F 3 c s ≤ s+1.26 := by
  have h₁ : 0 ≤ Table.cLower s := by unfold Table.cLower; split_ifs <;> norm_num
  exact ⟨((le_add_of_nonneg_right h₁).trans (low_640 ha hs)).trans
    (F_anti 3 s (by linarith) hc'),
    (F_anti 3 s (by norm_num) hc).trans (high_546 ha hs)⟩

theorem half_shift (ha : RamareAkhilesh) (hs : 0 ≤ s) :
    s ≤ F (1/2) 0.2 s ∧ F (1/2) 0.2 s ≤ s+1.25 := by
  constructor
  · rcases lt_or_ge s 6 with h|h
    · exact (Table.all_small hs ((exp_lt_exp.mpr (by linarith : s < 10)).trans exp_ten)).hLo h
    · exact half_six ha h
  · rcases lt_or_ge s 10 with h|h
    · exact (Table.all_small hs ((exp_lt_exp.mpr h).trans exp_ten)).hHi
    · exact half_ten ha h

theorem cubic_price (ha : RamareAkhilesh) (hr : 0 ≤ r) :
    r + FullPrice.cubicCV r ≤ F 3 (rowConst (exp r)) r := by
  simp only [rowConst,exp_lt_exp]
  rcases lt_or_ge r 3 with h|h
  · rw [ite_eq_left h]
    have he : FullPrice.cubicCV r = Table.sLower r := by
      simp only [FullPrice.cubicCV,Table.sLower,
        ite_eq_right (by linarith : ¬16 ≤ r),ite_eq_right (by linarith : ¬10 ≤ r),
        ite_eq_right (by linarith : ¬5 ≤ r),ite_eq_right (by linarith : ¬3.5 ≤ r),
        ite_eq_right h.not_ge]
    rw [he]
    exact (Table.all_small hr ((exp_lt_exp.mpr (by linarith : r < 10)).trans exp_ten)).sLo h
  rw [ite_eq_right h.not_gt]
  rcases lt_or_ge r 10 with h₁|h₁
  · rw [ite_eq_left h₁]
    have he : FullPrice.cubicCV r = Table.cLower r := by
      simp only [FullPrice.cubicCV,Table.cLower,
        ite_eq_right (by linarith : ¬16 ≤ r),ite_eq_right h₁.not_ge,ite_eq_left h]
    rw [he]
    exact low_640 ha hr
  rw [ite_eq_right h₁.not_gt]
  rcases lt_or_ge r 16 with h₂|h₂
  · rw [FullPrice.cubicCV,ite_eq_right h₂.not_ge,ite_eq_left h₁]
    exact (cubic_ten ha h₁).1
  · rw [FullPrice.cubicCV,ite_eq_left h₂]
    exact (cubic_sixteen ha h₂).1

theorem regime_price (ha : RamareAkhilesh) (hp : FullPrice.Regime r k c cv cup) :
    r + cv ≤ F k c r := by
  rcases hp.2.2 with ⟨hr,rfl,rfl,hcv,_⟩|⟨hr,rfl,rfl,hcv,_⟩
  · exact (add_le_add le_rfl hcv).trans (cubic_price ha (by linarith))
  · exact (add_le_add le_rfl hcv).trans (half_nineteen ha hr)

theorem regime_shift (ha : RamareAkhilesh) (hp : FullPrice.Regime r k c cv cup)
    (hr : 3 ≤ r) (hs : 0 ≤ s) : s ≤ F k c s ∧ F k c s ≤ s+cup := by
  rcases hp.2.2 with ⟨_,rfl,rfl,_,hcup⟩|⟨_,rfl,rfl,_,hcup⟩
  · have hc : 0.546 ≤ rowConst (exp r) ∧ rowConst (exp r) ≤ 0.64 := by
      simp only [rowConst,exp_lt_exp,ite_eq_right hr.not_gt]
      split <;> norm_num
    obtain ⟨hl,hu⟩ := cubic_shift ha hc.1 hc.2 hs
    exact ⟨hl,hu.trans (add_le_add le_rfl hcup)⟩
  obtain ⟨hl,hu⟩ := half_shift ha hs
  exact ⟨hl,hu.trans (add_le_add le_rfl hcup)⟩

end Ptwo.Full
