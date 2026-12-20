import Ptwo.SmallWideWeights
import Ptwo.SmallWideCalc

/-!
# A grid in the reciprocal coordinate u = L/T

The true Dickman argument is a fixed multiple of u minus one half.
A lower enclosure at a grid endpoint controls the entire following
interval by monotonicity of the profile.
-/

noncomputable section
open Real Ptwo.Fixed
namespace Ptwo.SmallWide

structure Ready (M A E : ℕ) : Prop where
  mpos : 0 < M
  mhi : M ≤ 136000000
  alo : 50000 ≤ A
  ahi : A ≤ 190000
  positive : ∀ i < 256, 0 < denominator M A i
  cost : amount M A + 1000000 ≤ micro E

theorem ready_of {M A E : ℕ} (h : earlyCheck M A E = true) : Ready M A E := by
  simp only [earlyCheck,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range] at h
  exact ⟨h.1.1.1.1.1,h.1.1.1.1.2,h.1.1.1.2,h.1.1.2,h.1.2,h.2⟩

structure Scene (x Z : ℝ) (M A E : ℕ) : Prop extends Ready M A E where
  hx : 1 ≤ x
  hl : 21.75 ≤ L x
  hm : L x ≤ (M:ℝ)/1000000
  hz : 37 ≤ Z
  ht : T Z/L x ≤ (A:ℝ)/1000000

variable {x Z : ℝ} {ρ : ℝ → ℝ} {M A E p i : ℕ}

def slope (x : ℝ) := (0.5+0.595/L x)/lam

theorem micro_value (n : ℕ) : value (micro n) = (n:ℝ)/1000000 := by
  rw [micro,value,Nat.cast_mul]
  unfold S
  push_cast
  ring

theorem z_eq (hl : 0 < L x) (p : ℕ) : z x p = slope x * (L x/T p) - 1/2 := by
  have := CellMass.lam_pos
  have ht := T_pos p
  unfold z budget slope
  field_simp
  ring

theorem dick_lo (h : Dickman ρ) (n : ℕ) :
    value (DickTable.lo S n) ≤ cumulative ρ (value n) := by
  have he := (DickTable.eval h S_pos n).1
  rw [F] at he
  exact (div_le_iff₀' scale_pos).mpr he

theorem dick_nine (h : Dickman ρ) : 1.7810723 ≤ cumulative ρ 9 := by
  have hk : 17810723000 ≤ DickTable.lo S (9*S) := by decide +kernel
  have he := (mono hk).trans (dick_lo h (9*S))
  norm_num [value,S] at he ⊢
  exact he

namespace Scene
variable (s : Scene x Z M A E)
include s

theorem Lpos : 0 < L x := by linarith only [s.hl]

theorem Lhi : L x ≤ 136 := by
  have hm : (M:ℝ) ≤ 136000000 := by exact_mod_cast s.mhi
  linarith only [s.hm,hm]

theorem amax : T Z/L x ≤ 0.19 := by
  have ha : (A:ℝ) ≤ 190000 := by exact_mod_cast s.ahi
  linarith only [s.ht,ha]

theorem Tle (hp : p ∈ below Z) : T p ≤ 0.19 * L x :=
  (T_mono (mem_below.mp hp).1.le).trans ((div_le_iff₀ s.Lpos).mp s.amax)

theorem z_pos (hp : p ∈ below Z) : 0 < z x p :=
  div_pos (budget_pos s.hl (s.Tle hp)).2 (T_pos _)

theorem factor_le : value (factorLo M) ≤ slope x := by
  have hM : 0 < micro M := Nat.mul_pos s.mpos (by decide)
  have hm : L x ≤ value (micro M) := (micro_value M).symm ▸ s.hm
  unfold factorLo slope
  refine (divL_le _ (by decide : 0 < 10000120500)).trans ?_
  rw [value_add,show value 5000000000 = 0.5 by norm_num [value,S],
    show value 10000120500 = lam by norm_num [value,S,lam]]
  apply div_le_div_of_nonneg_right _ CellMass.lam_pos.le
  refine add_le_add le_rfl ((divL_le _ hM).trans ?_)
  rw [show value 5950000000 = 0.595 by norm_num [value,S]]
  exact div_le_div_of_nonneg_left (by norm_num) s.Lpos hm

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

theorem argument_le (hp : p ∈ below Z) (hu : value (grid A i) ≤ L x/T p) :
    value (argument M A i) ≤ z x p := by
  have hz := s.z_pos hp
  have hs : 0 ≤ slope x := (nonneg _).trans s.factor_le
  have he := value_sub_max (mulL (factorLo M) (grid A i)) 5000000000
  refine he.trans_le (max_le ?_ hz.le)
  rw [z_eq s.Lpos,show value 5000000000 = 1/2 by norm_num [value,S]]
  exact sub_le_sub_right ((mulL_le _ _).trans
    (mul_le_mul s.factor_le hu (nonneg _) hs)) _

theorem price_le (h : Dickman ρ) (hp : p ∈ below Z) (hi : i < 256)
    (hu : value (grid A i) ≤ L x/T p) :
    1/(0.999999 * cumulative ρ (z x p)) - eg⁻¹ ≤ value (premium M A i) := by
  have hden := s.positive i hi
  have hd : value (denominator M A i) ≤ 0.999999 * cumulative ρ (z x p) := by
    unfold denominator
    refine (mulL_le _ _).trans ?_
    rw [show value 9999990000 = 0.999999 by norm_num [value,S]]
    exact mul_le_mul_of_nonneg_left
      ((dick_lo h _).trans (h.jmono (s.argument_le hp hu))) (by norm_num)
  have hval := value_sub_max (divU S (denominator M A i)) 5614594700
  refine le_trans (le_max_of_le_left ?_) hval.symm.le
  have h₁ := le_divU S hden
  rw [value_S] at h₁
  exact sub_le_sub ((one_div_le_one_div_of_le (pos hden) hd).trans h₁)
    ((show value 5614594700 = 0.56145947 by norm_num [value,S]).trans_le eg_inv_bounds.1.le)

theorem tail_price (h : Dickman ρ) (hu : 20 ≤ L x/T p) :
    1/(0.999999 * cumulative ρ (z x p)) - eg⁻¹ ≤ 0.0000008 := by
  have hsl : 0.499 ≤ slope x := by
    rw [slope,le_div_iff₀ CellMass.lam_pos]
    have hp := div_nonneg (by norm_num : (0:ℝ) ≤ 0.595) s.Lpos.le
    unfold lam
    linarith only [hp]
  have hz : 9 ≤ z x p := by
    rw [z_eq s.Lpos]
    linarith only [mul_le_mul hsl hu (by norm_num) (by linarith only [hsl] : 0 ≤ slope x)]
  have he := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 0.999999 * 1.7810723)
    (mul_le_mul_of_nonneg_left ((dick_nine h).trans (h.jmono hz)) (by norm_num))
  linarith only [he,eg_inv_bounds.1]

end Scene
end Ptwo.SmallWide
