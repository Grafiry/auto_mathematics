import Ptwo.CellMassDefs
import Ptwo.DickmanTail

/-! A nine-case proof of the two capacities at the prime 2.
No integral table or transcendental decision procedure is needed. -/
noncomputable section
open Real Ptwo.CellMass
namespace Ptwo
namespace CapacityTest

lemma exp102 : (2.77:ℝ) ≤ exp 1.02 := by
  rw [show (1.02:ℝ) = 1+0.02 by norm_num,exp_add]
  refine le_trans ?_ (mul_le_mul exp_one_gt_d9.le (add_one_le_exp 0.02)
    (by norm_num) (exp_pos _).le)
  norm_num

lemma exphalf : (5.385:ℝ) ≤ exp (3*T 3/2) := by
  have hh : 1+(log 2-0.0088) ≤ 3*T 3/2 := by
    linarith only [T_three_bounds.1,log_two_lt_d9]
  apply le_trans _ (exp_le_exp.mpr hh)
  rw [exp_add,sub_eq_add_neg,exp_add,exp_log (by norm_num : (0:ℝ)<2)]
  refine le_trans ?_ (mul_le_mul exp_one_gt_d9.le (mul_le_mul_of_nonneg_left
    (add_one_le_exp (-0.0088)) (by norm_num : (0:ℝ) ≤ 2)) (by norm_num) (exp_pos _).le)
  norm_num

lemma b_nn {c : ℝ} (hc : 0 ≤ c) (v : ℝ) : 0 ≤ B c v := by
  unfold B; split <;> positivity
lemma b_init {c v : ℝ} (hc : 0 ≤ c) (hc' : c ≤ 0.64) (hv : 0 ≤ v) :
    0.6 ≤ B c v := by
  have hu : exp (-3*v) ≤ 1 := exp_le_one_iff.mpr (by linarith)
  rw [B, ite_eq_left hv,le_div_iff₀ (by positivity)]
  nlinarith only [mul_le_mul hc' hu (exp_pos _).le (by norm_num)]
lemma b_tail {c v : ℝ} (hc : 0 ≤ c) (hu : 0 ≤ v) :
    1 - c*exp (-3*v) ≤ B c v := by
  rw [B,ite_eq_left hu,le_div_iff₀ (by positivity)]
  nlinarith only [sq_nonneg (c * exp (-3*v))]

lemma tail_coarse {c v : ℝ} (hc : 0 ≤ c) (hc' : c ≤ 0.64)
    (hv : T 3 ≤ v) {k : ℕ} (hk : (k:ℝ)/2 * T 3 ≤ v) :
    2 - 5.76 / (2.77 * 5.385^k) ≤ B c (v + 0.34)+B c (v+0.34-log 2) := by
  have hv' : 0 ≤ v+0.34-log 2 := by linarith only [hv, T_three_bounds.1,log_two_lt_d9]
  have hb₁ := b_tail hc (by linarith only [hv,T_three_bounds.1] : 0 ≤ v+0.34)
  have hb₂ := b_tail hc hv'
  rw [show -3*(v+0.34-log 2) = -3*(v+0.34) + (↑(3:ℕ):ℝ)*log 2 by norm_num; ring,
    exp_add,exp_nat_mul,exp_log (by norm_num : (0:ℝ)<2)] at hb₂
  have he : 2.77 * 5.385^k ≤ exp (3*(v+0.34)) := by
    apply le_trans (mul_le_mul exp102 (pow_le_pow_left₀ (by norm_num) exphalf k)
      (by positivity) (exp_pos _).le)
    rw [← exp_nat_mul,← exp_add]
    exact exp_le_exp.mpr (by linarith only [hk])
  have h₁ : exp (-3*(v+0.34)) ≤ 1/(2.77 * 5.385^k) := by
    rw [neg_mul,exp_neg,← one_div]
    exact div_le_div_of_nonneg_left zero_le_one (by positivity) he
  have h₂ := mul_le_mul hc' h₁ (exp_pos _).le (by norm_num)
  simp only [div_eq_mul_inv] at h₂ ⊢
  linarith only [hb₁,hb₂,h₂]

private lemma table {k : ℕ} (hk₁ : 3 ≤ k) (hk₂ : k ≤ 9) :
    (0.999999:ℝ)*(2-1.1229/(2*k.factorial)) ≤ 2-5.76/(2.77*5.385^(k-1)) := by
  interval_cases k <;> norm_num [Nat.factorial]

theorem capacity {ρ : ℝ → ℝ} (h : Dickman ρ)
    {c : ℝ} (hc : 0 ≤ c) (hc' : c ≤ 0.64) :
    Capacity (cumulative ρ) c 0.34 0.999999 := by
  intro v hv
  have ht := T_pos 3
  rcases le_or_gt v (T 3) with h₁|h₁
  · have hj : F (cumulative ρ) (T 3) v = v := by
      rw [F,h.jone (by positivity) ((div_le_one ht).mpr h₁),mul_div_cancel₀ _ ht.ne']
    rw [hj]
    have hhead := b_init hc hc' (by linarith : 0 ≤ v+0.34)
    rcases le_total v 0.5 with hl|hl
    · linarith only [hl,hhead,b_nn hc (v+0.34-log 2)]
    · have hmid := b_init hc hc' (show 0 ≤ v+0.34-log 2 by linarith only [hl,log_two_lt_d9])
      linarith only [h₁,hhead,hmid,T_three_bounds.2]
  · rcases le_or_gt (↑(9:ℕ)/2*T 3) v with h₉|h₉
    · apply le_trans _ (tail_coarse hc hc' h₁.le h₉)
      have hu : F (cumulative ρ) (T 3) v ≤ 2 := by
        apply le_trans (mul_le_mul_of_nonneg_left (h.jcap _) ht.le)
        rw [T_three,mul_assoc,inv_mul_cancel₀ eg_pos.ne',mul_one]
      exact le_trans (mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ)≤0.999999))
        (by norm_num)
    · let k := ⌈2*v/T 3⌉₊
      have hk₀ : 2*v/T 3 ≤ (k:ℝ) := Nat.le_ceil _
      have hk₁ : 3 ≤ k := by
        have hr : (2:ℝ) < k :=
          lt_of_lt_of_le ((lt_div_iff₀ ht).mpr (by linarith)) hk₀
        exact_mod_cast hr
      have hk₂ : k ≤ 9 := Nat.ceil_le.mpr ((div_le_iff₀ ht).mpr (by norm_num at h₉ ⊢; linarith only [h₉]))
      have hk₃ : v ≤ (k:ℝ)/2*T 3 := by linarith only [(div_le_iff₀ ht).mp hk₀]
      have hk₄ : ((k-1:ℕ):ℝ)/2*T 3 ≤ v := by
        have hu := Nat.ceil_lt_add_one (show 0 ≤ 2*v/T 3 by positivity)
        change (k:ℝ) < _ at hu
        have hg : (k:ℝ)-1 < 2*v/T 3 := by linarith only [hu]
        rw [Nat.cast_sub (by omega : 1 ≤ k),Nat.cast_one]
        linarith only [(lt_div_iff₀ ht).mp hg]
      exact (mul_le_mul_of_nonneg_left (h.half_tail hk₃) (by norm_num : (0:ℝ)≤0.999999)).trans
        ((table hk₁ hk₂).trans (tail_coarse hc hc' h₁.le hk₄))
end CapacityTest
end Ptwo
