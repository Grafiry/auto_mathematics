import Ptwo.FinishDefs
import Ptwo.Repeat

/-! The final budget is verified entirely by directed integer arithmetic.
A lower exponential at a negative argument supplies the logarithm witness. -/
noncomputable section
open Real Finset
namespace Ptwo.Finish
open Fixed Early.Calc

lemma negLower_spec (n : ℕ) : value (negLower n) ≤ Real.exp (-(value n)) := by
  have hd : 0 < (65536:ℕ) := by decide
  have h : value (S - divUp n 65536) ≤ Real.exp (-(value n)/65536) := by
    rw [value_sub_max,value_S]
    apply max_le _ (Real.exp_pos _).le
    have ht := Early.v_up n hd
    norm_num only [Nat.cast_ofNat] at ht
    exact (by linarith only [ht] : 1-value (divUp n 65536) ≤ -value n/65536+1).trans
      (Real.add_one_le_exp _)
  refine (Early.iter_le (x:=S - divUp n 65536) 16).trans ?_
  refine (pow_le_pow_left₀ (nonneg _) h _).trans_eq ?_
  rw [← Real.exp_nat_mul]
  congr 1
  norm_num
  ring

variable {r : Row} {x Z : ℝ}

lemma log_income {w a : ℕ} (ha : 0 < a)
    (h : a ≤ mulL 3499900000 (negLower w)) :
    value w ≤ Real.log (0.34999 / value a) := by
  have ha' := pos ha
  have hq := (Fixed.mono h).trans (mulL_le _ _)
  rw [show value 3499900000 = 0.34999 by norm_num [value,S]] at hq
  have hu := hq.trans (mul_le_mul_of_nonneg_left (negLower_spec w) (by norm_num))
  rw [Real.exp_neg,← div_eq_mul_inv,le_div_iff₀ (Real.exp_pos _)] at hu
  rw [Real.le_log_iff_exp_le (by positivity),le_div_iff₀ ha',mul_comm]
  exact hu

lemma income_le (h : Early.Valid r.run x Z) (hb : budget r = true) :
    value (income r) ≤ Early.reserve r.run := by
  simp only [budget,Bool.and_eq_true,decide_eq_true_eq] at hb
  obtain ⟨⟨⟨⟨ha,hlog⟩,hloss⟩,he⟩,_⟩ := hb
  have hpmin := h.pmin
  have hp : 0 < r.run.pmin - 1 := by omega
  have hv := Early.v_up S (show 0 < 2*(r.run.pmin-1) by omega)
  rw [value_S,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sub (by omega),Nat.cast_one] at hv
  have h₁ := divL_le S he
  rw [value_S] at h₁
  have h₂ := log_income ha hlog
  have h₃ : value (divL S (endPt r.run) + r.logWitness - invLoss r.run) ≤
      1/value (endPt r.run)+Real.log (0.34999/value r.run.amax) -
        1/(2*((r.run.pmin:ℝ)-1)) := by
    rw [value_sub hloss,value_add]
    exact sub_le_sub (add_le_add h₁ h₂) hv
  rw [income,Early.reserve]
  refine (mulL_le _ _).trans ?_
  rw [Early.v_eg]
  exact mul_le_mul eg_inv_bounds.1.le h₃ (nonneg _) (inv_nonneg.mpr eg_pos.le)

lemma repeated_le (h : Early.Valid r.run x Z) :
    Repeat.coeff x Z / (Z-1) ≤ value (repeatPay r.run) := by
  have hpmin := h.pmin
  have hp : 0 < r.run.pmin-1 := by omega
  have hZ : (37:ℝ) ≤ Z := le_trans (by exact_mod_cast hpmin) h.Zmin
  have hc : Repeat.coeff x Z ≤ value (repeatCode r.run) := by
    rw [Repeat.coeff,ite_eq_left hZ,repeatCode]
    split
    · split <;> norm_num [value,S]
    · rename_i hl
      have hn : ¬400000000000 ≤ r.run.low := by
        intro he
        have h₀ := (Fixed.mono he).trans h.low
        rw [show value 400000000000 = 40 by norm_num [value,S]] at h₀
        exact hl h₀
      rw [ite_eq_right hn]
      norm_num [value,S]
  refine le_trans ?_ (Early.v_up _ hp)
  refine div_le_div₀ (nonneg _) hc (by positivity) ?_
  rw [Nat.cast_sub (by omega),Nat.cast_one]
  linarith [h.Zmin]

lemma tail_mono {a b : ℝ} (ha : 3 ≤ a) (hab : a ≤ b) :
    b * Real.exp (-b/3) ≤ a * Real.exp (-a/3) := by
  have ha' : 0 < a := by linarith
  have h : b ≤ a * Real.exp ((b-a)/3) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) ha'.le)
    nlinarith [mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr ha)]
  exact (mul_le_mul_of_nonneg_right h (Real.exp_pos (-b/3)).le).trans_eq
    (by rw [mul_assoc,← Real.exp_add,show (b-a)/3+-b/3 = -a/3 by ring])

lemma large_square_le (h : Early.Valid r.run x Z) :
    3.41 * L x * Real.exp (-L x/3) ≤ value (tailPay r.run) := by
  have ht := tail_mono (by linarith [h.low21] : 3 ≤ value r.run.low) h.low
  have he := Early.v_floor r.run.low (by norm_num : (0:ℕ) < 3)
  rw [Nat.cast_ofNat] at he
  have hu := Early.neg_exp he
  rw [← neg_div] at hu
  have hl : 3.41*value r.run.low ≤ value (mulU 34100000000 r.run.low) := by
    simpa only [show value 34100000000 = 3.41 by norm_num [value,S]] using
      le_mulU 34100000000 r.run.low
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 3.41)).trans ?_
  rw [← mul_assoc]
  exact (mul_le_mul hl hu (Real.exp_pos _).le (nonneg _)).trans (le_mulU _ _)

theorem budget_real (h : Early.Valid r.run x Z) (hex : Exact r) (hb : budget r = true) :
    0.005 + (r.extra:ℝ)/1000000 + (r.cap:ℝ)/1000000 + Repeat.coeff x Z/(Z-1) +
      3.41*L x*Real.exp (-L x/3) + Early.paid r.run < Early.reserve r.run := by
  have hcost := income_le h hb
  simp only [budget,Bool.and_eq_true,decide_eq_true_eq] at hb
  have hle := (Fixed.value_lt.mpr hb.2).trans_le hcost
  rw [debit,value_add,value_add,value_add,value_add,value_add,
    show value 50000000 = 0.005 by norm_num [value,S],
    High.micro_value,High.micro_value] at hle
  unfold Exact at hex
  rw [Early.paid,hex]
  exact lt_of_le_of_lt (add_le_add_left (add_le_add
    (add_le_add_right (repeated_le h) _) (large_square_le h)) _) hle

end Ptwo.Finish
