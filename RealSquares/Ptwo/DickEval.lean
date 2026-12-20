import Ptwo.DickInt
import Ptwo.CellMassProfile

/-! Final interface for certified numerical estimates of F. -/
noncomputable section
open Ptwo.CellMass
namespace Ptwo.DickTable
variable {ρ : ℝ → ℝ} (h : Dickman ρ)
include h

theorem eval {t : ℕ} (ht : 0 < t) (r : ℕ) :
    (lo t r:ℝ) ≤ F (cumulative ρ) t r ∧ F (cumulative ρ) t r ≤ (hi t r:ℝ) := by
  have hv : 0 < (t:ℝ) := by exact_mod_cast ht
  unfold lo hi
  by_cases hh : r ≤ t
  · rw [ite_eq_left hh,ite_eq_left hh,F,h.jone (by positivity)
      ((div_le_one hv).mpr (by exact_mod_cast hh)),mul_div_cancel₀ _ hv.ne']
    exact ⟨le_rfl,le_rfl⟩
  rw [ite_eq_right hh,ite_eq_right hh]
  by_cases hu : 16*t ≤ r
  · rw [ite_eq_left hu,ite_eq_left hu,F]
    obtain ⟨h₁,h₂⟩ := beyond h (x:=(r:ℝ)/t) ((le_div_iff₀ hv).mpr (by exact_mod_cast hu))
    constructor
    · have hF : (((17810723*t/10000000:ℕ):ℝ))*10000000 ≤ 17810723*(t:ℝ) :=
        by exact_mod_cast Nat.div_mul_le_self (17810723*t) 10000000
      linarith only [hF,mul_le_mul_of_nonneg_left h₁ hv.le]
    · have hF : 17810725*(t:ℝ) < 10000000*((((17810725*t/10000000:ℕ):ℝ))+1) :=
        by exact_mod_cast Nat.lt_mul_div_succ (17810725*t) (by decide : 0 < 10000000)
      rw [Nat.cast_add,Nat.cast_one]
      linarith only [hF,mul_le_mul_of_nonneg_left h₂ hv.le]
  rw [ite_eq_right hu,ite_eq_right hu]
  obtain ⟨h₁,h₂⟩ := abs_sub_le_iff.mp (eval_mid h ht (not_le.mp hh) (not_le.mp hu))
  constructor
  · rcases le_total (slack t) (mid t r) with h₀|h₀
    · rw [Nat.cast_sub h₀]
      linarith only [h₂]
    · rw [Nat.sub_eq_zero_of_le h₀,Nat.cast_zero]
      exact CellMass.F_nonneg h.profile hv _
  · rw [Nat.cast_add]
    linarith only [h₁]

omit h in
theorem hom {c t : ℝ} (hc : 0 < c) (r : ℝ) :
    F (cumulative ρ) (c*t) (c*r) = c * F (cumulative ρ) t r := by
  rw [F,F,mul_div_mul_left _ _ hc.ne',mul_assoc]
end Ptwo.DickTable
