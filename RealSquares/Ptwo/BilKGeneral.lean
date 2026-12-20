import Ptwo.BilDefs
import Ptwo.LocalProduct
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Certified power majorants for the primorial comparison. The proof
bounds each prime factor directly, without computing a real primorial
cutoff or evaluating a logarithm numerically. -/
noncomputable section
open Finset Real
open scoped BigOperators
namespace Ptwo.Bil.K
open Local

def factor (a q p : ℕ) : ℝ := (3 * (p:ℝ) / ((p:ℝ)-1))^q / (p:ℝ)^a

lemma nonneg (a q : ℕ) {p : ℕ} (hp : 2 ≤ p) : 0 ≤ factor a q p := by
  have h1 : (2:ℝ) ≤ p := by exact_mod_cast hp
  have h2 : 0 < (p:ℝ)-1 := by linarith
  unfold factor
  positivity

lemma anti (a q : ℕ) {m n : ℕ} (hm : 2 ≤ m) (h : m ≤ n) :
    factor a q n ≤ factor a q m := by
  have h1 : (2:ℝ) ≤ m := by exact_mod_cast hm
  have h2 : (m:ℝ) ≤ n := by exact_mod_cast h
  have hx : 0 < (m:ℝ)-1 := by linarith
  have hy : 0 < (n:ℝ)-1 := by linarith
  have hm0 : 0 < (m:ℝ) := by linarith
  unfold factor
  apply div_le_div₀ (by positivity) _ (by positivity) (pow_le_pow_left₀ hm0.le h2 _)
  apply pow_le_pow_left₀ (by positivity)
  rw [div_le_div_iff₀ hy hx]
  linarith

lemma product_bound {T : Finset ℕ} {L U a q : ℕ}
    (hrange : ∀ p ∈ T, 2 ≤ p ∧ p ≤ L)
    (hcover : ∀ p ∈ range U, p.Prime → p ∈ T)
    (hu : 2 ≤ U) (hl : 1 ≤ factor a q L) (hu' : factor a q U ≤ 1) (d : ℕ) :
    (∏ p ∈ d.primeFactors, factor a q p) ≤ ∏ p ∈ T, factor a q p := by
  calc
    _ ≤ ∏ p ∈ d.primeFactors, if p ∈ T then factor a q p else 1 := by
      apply prod_le_prod (fun p hp ↦ nonneg _ _ (Nat.mem_primeFactors.mp hp).1.two_le)
      intro p hp
      split
      · exact le_rfl
      · rename_i h
        have hge : U ≤ p :=
          le_of_not_gt fun hlt ↦ h (hcover p (mem_range.mpr hlt) (Nat.mem_primeFactors.mp hp).1)
        exact (anti _ _ hu hge).trans hu'
    _ ≤ _ := by
      rw [← prod_filter]
      apply prod_le_prod_of_subset_of_one_le (fun _ h ↦ (mem_filter.mp h).2)
      · exact fun p hp ↦ nonneg _ _ (hrange p (mem_filter.mp hp).2).1
      · exact fun p hp _ ↦ hl.trans (anti a q (hrange p hp).1 (hrange p hp).2)

lemma product_identity {k : ℕ} (hk : Squarefree k) (a q : ℕ) :
    (∏ p ∈ k.primeFactors, factor a q p) =
    ((3:ℝ)^k.primeFactors.card * k / k.totient)^q / (k:ℝ)^a := by
  unfold factor
  rw [prod_div_distrib,prod_pow,prod_pow,prod_div_distrib,prod_mul_distrib,prod_const]
  rw [show (∏ p ∈ k.primeFactors, (p:ℝ)) = k from euler_id hk,
    show (∏ p ∈ k.primeFactors, ((p:ℝ)-1)) = k.totient from euler_phi hk]

lemma exp_lower (n : ℕ) {z : ℝ} (hz : 0 ≤ z) :
    (2.71828:ℝ)^n * (z/64+1)^64 ≤ Real.exp (n+z) := by
  have h₁ := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.71828)
    (show (2.71828:ℝ) ≤ Real.exp 1 by linarith [Real.exp_one_gt_d9]) n
  have h₂ := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ z/64+1) (Real.add_one_le_exp _) 64
  refine (mul_le_mul h₁ h₂ (by positivity) (by positivity)).trans_eq ?_
  rw [← Real.exp_nat_mul,← Real.exp_nat_mul,← Real.exp_add]
  congr 1
  push_cast
  ring

lemma majorant {R C : ℝ} (hr : 1 ≤ R) {a q : ℕ} (hq : 0 < q)
    (hprod : ∀ k : ℕ, (∏ p ∈ k.primeFactors, factor a q p) ≤ Real.exp (q*C)) :
    KBound R (Real.exp (C + (a:ℝ)*(2*Real.log R)/q)) := by
  intro k hk hkR
  have hr0 := zero_lt_one.trans_le hr
  have hq0 : 0 < (q:ℝ) := by exact_mod_cast hq
  have hk0 : 0 < (k:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk.ne_zero
  have hφ : 0 < (k.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero hk.ne_zero)
  have h := hprod k
  rw [product_identity hk,div_le_iff₀ (by positivity : 0 < (k:ℝ)^a)] at h
  apply (div_le_iff₀ hφ).mp
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) hq.ne').mp
  calc
    _ ≤ Real.exp (q*C) * (R^2)^a :=
      h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hk0.le hkR a) (Real.exp_pos _).le)
    _ = _ := by
      rw [← Real.exp_nat_mul, show (q:ℝ)*(C+a*(2*Real.log R)/q) =
        q*C + a*Real.log (R^2) by rw [Real.log_pow];push_cast;field_simp]
      rw [Real.exp_add, Real.exp_nat_mul (Real.log (R^2)),Real.exp_log (by positivity)]

end Ptwo.Bil.K

namespace Ptwo
lemma KBound.mono {R K K' : ℝ} (h : KBound R K) (h' : K ≤ K') : KBound R K' :=
  fun k hk hkR ↦ (h k hk hkR).trans (mul_le_mul_of_nonneg_right h' (Nat.cast_nonneg _))

lemma KBound.min {R K K' : ℝ} (h : KBound R K) (h' : KBound R K') : KBound R (Min.min K K') := by
  rcases le_total K K' with hl|hr
  · rwa [min_eq_left hl]
  · rwa [min_eq_right hr]

end Ptwo
