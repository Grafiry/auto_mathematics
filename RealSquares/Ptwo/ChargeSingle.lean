import Ptwo.ChargeFactors

/-!
# Evaluation of a square supported on earlier primes

If the cofactor meets none of the permitted primes, the sum is its
base value. If at most one prime q is present, the only other possible
value is the exact singleton test. This does not require independence
or disjointness assumptions on the composite indices.
-/

noncomputable section
open Finset
namespace Ptwo.Charge

variable {m a b c p q : ℕ} {ell Z : ℝ} {P : Plan}

theorem U_base {S : Finset ℕ} {y : ℕ → ℝ} {n : ℕ}
    (h : ∀ d ∈ S, ∀ r ∈ d.primeFactors, ¬ r ∣ n) : U S y n = base S y := by
  refine sum_congr rfl fun d hd => ?_
  have he : ram d n = 1 := prod_eq_one fun r hr => ite_eq_right (h d hd r hr)
  rw [he, mul_one]

theorem ram_single {n d : ℕ} (hd : d ≠ 0) (hq : q.Prime) (hqn : q ∣ n)
    (h : ∀ r ∈ d.primeFactors, r ∣ n → r = q) :
    ram d n = if q ∣ d then 1 - (q:ℝ) else 1 := by
  unfold ram
  by_cases hqd : q ∣ d
  · have hmem := Nat.mem_primeFactors.mpr ⟨hq,hqd,hd⟩
    rw [prod_eq_single_of_mem q hmem, ite_eq_left hqd, ite_eq_left hqn]
    exact fun r hr hne => ite_eq_right (fun hrn => hne (h r hr hrn))
  · rw [ite_eq_right hqd]
    refine prod_eq_one fun r hr => ?_
    have hnr : ¬ r ∣ n := by
      intro hnr
      rw [h r hr hnr] at hr
      exact hqd (Nat.mem_primeFactors.mp hr).2.1
    exact ite_eq_right hnr

theorem U_single {S : Finset ℕ} {y : ℕ → ℝ} {n : ℕ}
    (hd : ∀ d ∈ S, d ≠ 0) (hq : q.Prime) (hqn : q ∣ n)
    (h : ∀ d ∈ S, ∀ r ∈ d.primeFactors, r ∣ n → r = q) :
    U S y n = onePrime S y q := by
  unfold U onePrime base
  rw [sum_filter, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun d hd' => ?_
  rw [ram_single (hd d hd') hq hqn (h d hd')]
  split <;> ring

theorem mark_nonneg (P : Plan) (m p : ℕ) : 0 ≤ mark P m p := by
  unfold mark; split <;> positivity

theorem repeat_nonneg (P : Plan) (m p : ℕ) : 0 ≤ repeatMark P m p := by
  unfold repeatMark; split <;> positivity

theorem charge_nonneg (hell : 0 ≤ ell) (Z : ℝ) (P : Plan) (m : ℕ) :
    0 ≤ charge ell Z P m := by
  unfold charge
  exact add_nonneg (add_nonneg (sum_nonneg fun p _ => mark_nonneg _ _ _)
    (sum_nonneg fun p _ => repeat_nonneg _ _ _)) (by split <;> positivity)

theorem first_mark (hv : Valid ell Z P) (f : First m a b c) (ha : (a:ℝ) < Real.exp ell) :
    mark P m a = (base (P.S a) (P.y a))^2 := by
  have hn : U (P.S a) (P.y a) (m/a) = base (P.S a) (P.y a) := by
    apply U_base
    intro d hd r hr hrm
    have hlt := (hv.support a f.pa ha d hd).2.2 r hr
    exact (not_le.mpr hlt) (f.least r (Nat.mem_primeFactors.mp hr).1
      (hrm.trans (Nat.div_dvd_of_dvd f.dvd₁)))
  rw [mark, ite_eq_left f.dvd₁, hn]

theorem first_repeat (hv : Valid ell Z P) (f : First m a b c)
    (ha : (a:ℝ) < Z) (hna : ¬ P.small a) (he : a = b) :
    Real.log a ≤ repeatMark P m a := by
  have hn : U (P.V a) (P.z a) (m/a^2) = base (P.V a) (P.z a) := by
    apply U_base
    intro d hd r hr hrm
    have hlt := (hv.square_support a f.pa ha hna d hd).2 r hr
    exact (not_le.mpr hlt) (f.least r (Nat.mem_primeFactors.mp hr).1
      (hrm.trans (Nat.div_dvd_of_dvd (f.sq₁ he))))
  rw [repeatMark, ite_eq_left (f.sq₁ he), hn]
  exact (Real.sq_sqrt (log_nonneg f.pa)).symm.trans_le
    (pow_le_pow_left₀ (Real.sqrt_nonneg _) (hv.square_head a f.pa ha hna) 2)

private theorem square_min {A y L t : ℝ} (ha : 0 ≤ A) (ht : 0 ≤ t)
    (hh : L ≤ A^2) (hy : min A (Real.sqrt t) ≤ y) :
    min L t ≤ y^2 := by
  rcases le_total A (Real.sqrt t) with h|h
  · rw [min_eq_left h] at hy
    exact (min_le_left L t).trans (hh.trans (pow_le_pow_left₀ ha hy 2))
  · rw [min_eq_right h] at hy
    exact (min_le_right L t).trans ((Real.sq_sqrt ht).symm.trans_le
      (pow_le_pow_left₀ (Real.sqrt_nonneg _) hy 2))

theorem later_mark (hv : Valid ell Z P) (hp : p.Prime) (hpm : p ∣ m)
    (hpe : (p:ℝ) < Real.exp ell) (hnp : ¬ P.small p)
    (hq : q.Prime) (hnq : ¬ P.small q)
    (h : ∀ d ∈ P.S p, ∀ r ∈ d.primeFactors, r ∣ m → r = q) :
    min (ell - Real.log p) (Real.log q) ≤ mark P m p := by
  rw [mark, ite_eq_left hpm]
  apply square_min (hv.nonneg p hp hpe) (log_nonneg hq) (hv.head p hp hpe hnp)
  have hn : ∀ d ∈ P.S p, ∀ r ∈ d.primeFactors, r ∣ m/p → r = q :=
    fun d hd r hr hrd => h d hd r hr (hrd.trans (Nat.div_dvd_of_dvd hpm))
  by_cases hex : q ∣ m/p ∧ ∃ d ∈ P.S p, q ∣ d
  · have hd : ∀ d ∈ P.S p, d ≠ 0 := fun d hd => (hv.support p hp hpe d hd).1.ne_zero
    rw [U_single hd hq hex.1 hn]
    exact hv.single p hp hpe hnp q hq hnq hex.2
  · have hnone : ∀ d ∈ P.S p, ∀ r ∈ d.primeFactors, ¬ r ∣ m/p := by
      intro d hd r hr hrd
      have he := hn d hd r hr hrd
      subst r
      exact hex ⟨hrd,d,hd,(Nat.mem_primeFactors.mp hr).2.1⟩
    rw [U_base hnone]
    exact min_le_left _ _

end Ptwo.Charge
