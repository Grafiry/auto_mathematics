import Ptwo.Local
import Ptwo.Product
import Ptwo.ChargeTailSmall

/-! Enlarged local radius, using the already verified matrix bound. -/

noncomputable section
open Real Finset
namespace Ptwo.Boost

theorem local_bound {x R : ℝ} {a : ℕ} {S : Finset ℕ}
    (hx : 1 ≤ x) (ha : 0 < a) (hr : exp 3 ≤ R)
    (hscale : R^2 ≤ 3.33 * H x / a)
    (hS : ∀ d ∈ S, Squarefree d ∧ (d:ℝ) ≤ R) (y : ℕ → ℝ) :
    cost x a S y ≤ localNorm R 3 S y / a := by
  have hR := (exp_pos _).trans_le hr
  have hc := Trig.cubic_global (Trig.H_pos hx) (by exact_mod_cast ha : 0 < (a:ℝ)) hR
  refine Local.local_form hx ha hR (by norm_num) (by norm_num) hc hscale ?_ hS y
  have hcap : Local.cap R ≤ 0.415 := by
    rw [Local.cap,ite_eq_right (not_lt.mpr hr)]
    split <;> norm_num
  have hz := Trig.zeta_nonneg 3
  calc
    _ ≤ 2*0.08*1.203*(3.33:ℝ)^3*0.415 := by
      gcongr
      · exact Local.cap_nonneg _
      · exact Trig.zeta_three
    _ ≤ _ := by norm_num

private theorem exp120 : exp 1.2 ≤ 3.326 := by
  have h := exp_bound' (by norm_num : (0:ℝ) ≤ 0.2) (by norm_num) (show 0 < 5 by decide)
  norm_num [sum_range_succ,Nat.factorial] at h
  have he : exp 0.2 ≤ 1.222 := by norm_num; linarith only [h]
  rw [show (1.2:ℝ) = 1 + 0.2 by norm_num,exp_add]
  exact (mul_le_mul exp_one_lt_d9.le he (exp_nonneg 0.2) (by norm_num)).trans (by norm_num)

theorem scale_ineq (hrs : Rosser23) (ha : AxlerProduct) {x R : ℝ} {p : ℕ}
    (hx : 1 ≤ x) (hl : 21.75 ≤ L x) (hp : p.Prime) (hp3 : 3 ≤ p)
    (hR : 0 < R) (hr : 2*log R ≤ L x - lam*T p + 1.2) :
    R^2 ≤ 3.33*H x / p := by
  have hpr := Product.log_le hrs ha (show 2 < (p:ℝ) by exact_mod_cast (show 2 < p from hp3))
  have hx' : 0 < x+1 := by linarith
  have hL : 500 ≤ x+1 := by
    calc
      _ ≤ (2:ℝ)^10 := by norm_num
      _ ≤ (exp 1)^10 := pow_le_pow_left₀ (by norm_num)
        (by linarith only [exp_one_gt_d9]) 10
      _ = exp ((↑(10:ℕ):ℝ)*1) := (exp_nat_mul _ _).symm
      _ ≤ exp (L x) := exp_le_exp.mpr (by push_cast; linarith)
      _ = _ := exp_log hx'
  have hpp := zero_lt_one.trans (prime_gt hp)
  have he : log (R^2*p) ≤ log (x+1) + 1.2 := by
    rw [log_mul (by positivity) hpp.ne',Real.log_pow]
    push_cast
    unfold L at hr
    linarith only [hr,hpr]
  rw [le_div_iff₀ hpp]
  refine ((log_le_iff_le_exp (by positivity)).mp he).trans ?_
  rw [exp_add,exp_log hx']
  refine (mul_le_mul_of_nonneg_left exp120 hx'.le).trans ?_
  unfold H
  linarith only [hL]

end Ptwo.Boost
