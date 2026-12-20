import Ptwo.FullPrefix
import Ptwo.GammaNumeric

/-! Outward logarithms from the corrected harmonic sums. -/

noncomputable section
open Real Finset Ptwo.Fixed
namespace Ptwo.Full.Table

variable {p e b : ℕ} {r : ℝ}

theorem value_mul (n k : ℕ) : value (n*k) = n * value k := by
  rw [value,value,Nat.cast_mul,mul_div_assoc]

theorem floor_unit (d : ℕ) : value (S/d) ≤ 1/(d:ℝ) := by
  by_cases h : d = 0
  · simp [h]
  have hS := scale_pos
  unfold value
  rw [div_le_div_iff₀ hS (by positivity),one_mul]
  exact_mod_cast Nat.div_mul_le_self S d

theorem ceil_unit (d : ℕ) : 1/(d:ℝ) ≤ value (S/d+1) := by
  by_cases h : d = 0
  · simpa [h] using nonneg (S/d+1)
  have hd := Nat.pos_of_ne_zero h
  unfold value
  rw [div_le_div_iff₀ (by positivity) scale_pos,one_mul]
  exact_mod_cast (show S ≤ (S/d+1)*d by rw [add_mul,one_mul]; exact (Nat.lt_div_mul_add hd).le)

theorem hm_bounds (p : ℕ) :
    value (hm p) ≤ (harmonic p:ℝ) ∧ (harmonic p:ℝ) ≤ value (hm p) + value p := by
  induction p with
  | zero => simp [hm,harmonic]
  | succ p ih =>
    rw [hm_succ,value_add,harmonic_succ,value_add p 1]
    push_cast
    have h₁ := floor_unit (p+1)
    have h₂ := ceil_unit (p+1)
    rw [value_add] at h₂
    push_cast at h₁ h₂
    simp only [one_div] at h₁ h₂
    constructor <;> linarith only [ih.1,ih.2,h₁,h₂]

theorem log_nat_lo (hp : 1 ≤ p) :
    (harmonic p:ℝ) - eulerMascheroniConstant - 1/(2*p) ≤ log p := by
  have h := (Gamma.sandwich hp).1
  unfold Gamma.seq Gamma.corr at h
  have hp' : 1 ≤ (p:ℝ) := by exact_mod_cast hp
  have h₁ : (1/120)/(p:ℝ)^4 ≤ (1/12)/(p:ℝ)^2 := by
    field_simp
    nlinarith
  rw [neg_div] at h
  rw [show 1/(2*(p:ℝ)) = (1/2)/p by ring]
  linarith only [h,h₁]

theorem log_nat_hi (hp : 1 ≤ p) :
    log (p+1:ℕ) ≤ (harmonic p:ℝ) - eulerMascheroniConstant + 1/(2*p) := by
  have h := (Gamma.sandwich (show 1 ≤ p+1 by omega)).2
  unfold Gamma.seq Gamma.corr at h
  rw [harmonic_succ] at h
  push_cast at h ⊢
  have hp' : 1 ≤ (p:ℝ) := by exact_mod_cast hp
  have h₁ : ((p:ℝ)+1)⁻¹ + (-(1/2))/((p:ℝ)+1) + (1/12)/((p:ℝ)+1)^2 ≤ 1/(2*p) := by
    field_simp
    nlinarith
  simp only [zero_div,sub_zero] at h
  linarith only [h,h₁]

theorem log_mesh (hr : 0 ≤ r) (hp : 1 ≤ p) (hb : b = 2^e)
    (hl : (p:ℝ) ≤ b*exp r) (hu : b*exp r < ((p+1:ℕ):ℝ)) :
    value (logLo e p (hm p)) ≤ r ∧ r ≤ value (logHi e p (hm p)) := by
  have hp' : 0 < (p:ℝ) := by exact_mod_cast hp
  have hb' : 0 < (b:ℝ) := by rw [hb]; positivity
  have hlog : log ((b:ℝ)*exp r) = e*log 2+r := by
    rw [log_mul hb'.ne' (exp_pos _).ne', hb, Nat.cast_pow, Nat.cast_ofNat, log_pow, log_exp]
  have h₁ := (log_le_log hp' hl).trans_eq hlog
  have h₂ := hlog.symm.trans_le (log_le_log (mul_pos hb' (exp_pos r)) hu.le)
  obtain ⟨h₃,h₄⟩ := hm_bounds p
  have h₅ : 1/(2*(p:ℝ)) ≤ value (S/(2*p)+1) := by simpa using ceil_unit (2*p)
  have h₆ := mul_le_mul_of_nonneg_left log_two_lt_d9.le (Nat.cast_nonneg (α:=ℝ) e)
  have h₇ := mul_le_mul_of_nonneg_left log_two_gt_d9.le (Nat.cast_nonneg (α:=ℝ) e)
  have hlo : value 5772156800 = 0.57721568 := by norm_num [value,S]
  have hhi : value 5772156600 = 0.57721566 := by norm_num [value,S]
  have hl₂ : value 6931471808 = 0.6931471808 := by norm_num [value,S]
  have hh₂ : value 6931471803 = 0.6931471803 := by norm_num [value,S]
  constructor
  · rw [logLo,value_sub_max, max_le_iff]
    refine ⟨?_,hr⟩
    rw [value_add,value_add,hlo,value_mul,hl₂]
    linarith only [h₁,h₃,h₅,h₆,Gamma.bounds.2,log_nat_lo hp]
  · rw [logHi,value_sub_max,value_add,value_add,value_add 5772156600,hhi,value_mul,hh₂]
    apply le_max_of_le_left
    linarith only [h₂,h₄,h₅,h₇,Gamma.bounds.1,log_nat_hi hp]

end Ptwo.Full.Table
