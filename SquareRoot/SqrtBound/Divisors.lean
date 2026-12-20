import SqrtBound.Exponents
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp

/-! Uniform elementary divisor bound. The exponent budget is independent
of the integer being counted. -/

noncomputable section
open Filter Finset
namespace RootSieve
namespace Div

private lemma rpow_prod (s : Finset ℕ) (f : ℕ → ℕ) (θ : ℝ) :
    (∏ x ∈ s, (f x : ℝ) ^ θ) = (↑(∏ x ∈ s, f x) : ℝ) ^ θ := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [prod_insert ha, prod_insert ha, Nat.cast_mul, Real.mul_rpow (by positivity)
      (by positivity), ih]

private lemma localFactor {θ u : ℝ} (hθ : 0 < θ) (hu : 0 < u)
    (hu' : 1+u = (2:ℝ)^θ) (P : ℕ) (hP : ∀ p ≥ P, 2 ≤ (p:ℝ)^θ)
    (p a : ℕ) (hp : 2 ≤ p) :
    (↑(a+1) : ℝ) ≤ (if p < P then 1+1/u else 1) * (↑(p^a) : ℝ)^θ := by
  rw [Nat.cast_pow, ← Real.rpow_natCast_mul (by positivity), mul_comm (a:ℝ),
    Real.rpow_mul_natCast (by positivity)]
  split
  · have hbase : 1+u ≤ (p:ℝ) ^ θ := hu'.trans_le
      (Real.rpow_le_rpow (by norm_num) (by exact_mod_cast hp) hθ.le)
    have hm := (one_add_mul_le_pow (show -2 ≤ u by linarith) a).trans
      (pow_le_pow_left₀ (by positivity) hbase a)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ 1 + 1/u))
    push_cast
    field_simp
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) a) (sq_nonneg u)]
  · rename_i h
    rw [one_mul]
    apply le_trans _ (pow_le_pow_left₀ (by norm_num) (hP p (not_lt.mp h)) a)
    exact_mod_cast (Nat.lt_two_pow_self (n := a))

theorem uniform {θ : ℝ} (hθ : 0 < θ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, n ≠ 0 → (n.divisors.card : ℝ) ≤ C*n^θ := by
  obtain ⟨P,hP⟩ := eventually_atTop.1
    (((tendsto_rpow_atTop hθ).comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (2:ℝ)))
  let u : ℝ := 2^θ - 1
  have hu : 0 < u := sub_pos.mpr (Real.one_lt_rpow (by norm_num) hθ)
  let c := 1 + 1/u
  have hc : 1 ≤ c := le_add_of_nonneg_right (by positivity)
  have hc' : 0 < c := zero_lt_one.trans_le hc
  refine ⟨c^P, by positivity, fun n hn => ?_⟩
  rw [Nat.card_divisors hn, Nat.cast_prod]
  calc
    _ ≤ ∏ p ∈ n.primeFactors, (if p < P then c else 1) *
        (↑(p ^ n.factorization p) : ℝ)^θ := by
      exact prod_le_prod (fun p _ => by positivity) fun p hp =>
        localFactor hθ hu (by unfold u; ring) P hP p _ (Nat.prime_of_mem_primeFactors hp).two_le
    _ = c^((n.primeFactors.filter fun p => p<P).card) * (n:ℝ)^θ := by
      rw [prod_mul_distrib, ← prod_filter (fun p => p < P) (fun _ => c), prod_const,
        rpow_prod _ (fun p => p ^ n.factorization p), ← Nat.prod_primeFactors_pow_factorization hn]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply pow_le_pow_right₀ hc
      exact (card_le_card (show n.primeFactors.filter (· < P) ⊆ range P from
        fun _ hx => mem_range.mpr (mem_filter.mp hx).2)).trans_eq (card_range P)
end Div

def DivBudget (T Y : ℝ) : Prop :=
  ∀ n : ℕ, n ≠ 0 → (n : ℝ) ≤ T^8 → (n.divisors.card : ℝ) ≤ Y

theorem divBudget_eventually {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, DivBudget T (T^ε) := by
  obtain ⟨C, _, hC⟩ := Div.uniform (show 0 < ε/16 by positivity)
  filter_upwards [eventually_gt_atTop 1, (tendsto_rpow_atTop (show 0 < ε/2 by positivity)).eventually
    (eventually_ge_atTop C)] with T hT hTC
  have hT' : 0 < T := zero_lt_one.trans hT
  intro n hn h
  refine (hC n hn).trans ?_
  calc
    _ ≤ T^(ε/2) * (T^8)^(ε/16) :=
      mul_le_mul hTC (Real.rpow_le_rpow (by positivity) h (by positivity)) (by positivity)
       (by positivity)
    _ = T^ε := by
      rw [← Real.rpow_natCast_mul hT'.le, ← Real.rpow_add hT']
      norm_num
      congr 1
      ring
end RootSieve
