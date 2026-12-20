import Ptwo.BilMean
import Ptwo.BilPrimes

/-! Recover all harmonic frequencies from a common increasing cutoff, then
apply Cauchy's inequality over the actual prime subset. -/
noncomputable section
open Finset Filter Real
open scoped BigOperators Topology
namespace Ptwo.Bil
open Trig

def full (S : Finset ℕ) (y : ℕ → ℝ) (x P : ℝ) (n : ℕ) : ℂ :=
  ((P/n:ℝ):ℂ)*plus S y x n

variable {x P R K : ℝ} {A S : Finset ℕ}

private lemma scaled_mode {i : Freq} (hp : 0 < P) (hk : 0 < i.1)
    (hi : 0 < i.2) {n : ℕ} (hn : 0 < n) (x : ℝ) :
    ((P/n:ℝ):ℂ)*freq x n i.1 i.2 =
      if i.1.Coprime i.2 then atom x P i n else 0 := by
  have h₁ : (i.2:ℝ)/(n*(i.1:ℝ)) = ratio i / n := by unfold ratio; field_simp
  have h₂ : size x P i * P / n = H x * (ratio i / n) := by unfold size; field_simp
  by_cases hc : i.1.Coprime i.2
  · rw [freq,ite_eq_left ⟨hc,hi.ne'⟩,ite_eq_left hc,atom,amp,h₂,mode,h₁,
      ← mul_div_assoc (X x),Complex.ofReal_mul,mul_assoc]
  · simp [freq,hc]

lemma poly_eq (hS : Support S R) (hp : 0 < P) (y : ℕ → ℝ) (x : ℝ)
    {n : ℕ} (hn : 0 < n) (N : ℕ) :
    poly S y x P N n =
      ((P/n:ℝ):ℂ) * ∑ k ∈ keys S, (coeff S y k:ℂ) * ∑ h ∈ range (N+1), freq x n k h := by
  rw [poly,frequencies,sum_filter,sum_product,mul_sum]
  apply sum_congr rfl
  intro k hk
  have hI : Icc 1 N ⊆ range (N+1) := fun h hh ↦
    mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp hh).2)
  have he : (∑ h ∈ Icc 1 N, freq x n k h) = ∑ h ∈ range (N+1), freq x n k h := by
    apply sum_subset hI
    intro h hr hi
    have h0 : h = 0 := by
      have := mem_range.mp hr
      rw [mem_Icc] at hi
      omega
    simp [h0,freq]
  rw [← he,mul_sum,mul_sum]
  apply sum_congr rfl
  intro h hh
  have hi : 0 < h := (mem_Icc.mp hh).1
  rw [mul_left_comm,scaled_mode (i:=(k,h)) hp (hS.keys.pos hk) hi hn x]
  simp [bval,mul_ite]

lemma poly_limit (hx : 1 ≤ x) (hp : 0 < P) (hS : Support S R) (y : ℕ → ℝ)
    {n : ℕ} (hn : 0 < n) :
    Tendsto (fun N ↦ poly S y x P N n) atTop (𝓝 (full S y x P n)) := by
  simp only [poly_eq hS hp y x hn,full,plus]
  apply Tendsto.const_mul
  apply tendsto_finsetSum
  intro k hk
  exact (((summable_freq hx hn (hS.keys.pos hk)).hasSum.tendsto_sum_nat).comp
    (tendsto_add_atTop_nat 1)).const_mul _

lemma full_mean (hx : 1 ≤ x) (hp : 7 ≤ P) (hr : 0 < R) (hk : 0 < K)
    (hS : Support S R) (hK : KBound R K) (y : ℕ → ℝ) :
    (∑ n ∈ sample P, ‖full S y x P n‖^2) ≤
      P * meanScale x P R K * halfNorm R S y^2 := by
  have hp0 : 0 < P := by linarith
  have h : Tendsto (fun N ↦ ∑ n ∈ sample P, ‖poly S y x P N n‖^2) atTop
      (𝓝 (∑ n ∈ sample P, ‖full S y x P n‖^2)) := by
    apply tendsto_finsetSum
    intro n hn
    have hn0 : 0 < (n:ℝ) := hp0.trans_le (sample_loc (by linarith) hn).lo
    exact (poly_limit hx hp0 hS y (by exact_mod_cast hn0 : 0 < n)).norm.pow 2
  exact le_of_tendsto' h (finite_mean hx hp hr hk hS hK y)

lemma average_abs (hx : 1 ≤ x) (hp : 0 < P) (hS : Support S R) (y : ℕ → ℝ)
    (hA : ∀ p ∈ A, p.Prime ∧ P ≤ (p:ℝ) ∧ (p:ℝ) ≤ 2*P) :
    |(∑ p ∈ A, cost x p S y) - sqNorm S y * ∑ p ∈ A, 1 / (p:ℝ)| ≤
      (2/P) * ∑ p ∈ A, ‖full S y x P p‖ := by
  rw [mul_sum,← sum_sub_distrib,mul_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro p hp'
  have h := (hA p hp').1.pos
  have hp0 : 0 < (p:ℝ) := by exact_mod_cast h
  rw [show cost x p S y - sqNorm S y * (1/(p:ℝ)) =
      ((p:ℝ)*cost x p S y - sqNorm S y)/p by field_simp,abs_div,abs_of_pos hp0,
    full,norm_mul,Complex.norm_of_nonneg (div_pos hp hp0).le]
  exact (div_le_div_of_nonneg_right (cost_error_abs hS y hx h) hp0.le).trans_eq (by field_simp)

lemma mean_cauchy (hx : 1 ≤ x) (hp : 0 < P) (hu : 100 ≤ Real.log P)
    (hr : 0 < R) (hk : 0 < K) (hK : KBound R K)
    (hA : ∀ p ∈ A, p.Prime ∧ P ≤ (p:ℝ) ∧ (p:ℝ) ≤ 2*P)
    (hS : Support S R) (y : ℕ → ℝ) :
    ((2/P) * ∑ p ∈ A, ‖full S y x P p‖)^2 ≤
      halfNorm R S y^2 * bilErrorSq (H x) P R K := by
  have hp7 : 7 ≤ P := by linarith [log_half hp]
  have hu0 : 0 < Real.log P := by linarith
  have hsub : A ⊆ sample P := by
    intro p h
    exact mem_Icc.mpr ⟨Nat.ceil_le.mpr (hA p h).2.1,Nat.le_floor (hA p h).2.2⟩
  have hsum := (sum_le_sum_of_subset_of_nonneg
    (f:=fun n ↦ ‖full S y x P n‖^2) hsub (fun _ _ _ ↦ sq_nonneg _)).trans
      (full_mean hx hp7 hr hk hS hK y)
  have hcs : (∑ p ∈ A, ‖full S y x P p‖)^2 ≤ A.card * ∑ p ∈ A, ‖full S y x P p‖^2 := by
    simpa using sum_mul_sq_le_sq_mul_sq A (fun _ ↦ (1:ℝ)) (fun p ↦ ‖full S y x P p‖)
  have hle := hcs.trans (mul_le_mul (prime_count hp hu hA) hsum
    (sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity))
  rw [mul_pow]
  refine (mul_le_mul_of_nonneg_left hle (sq_nonneg (2/P))).trans_eq ?_
  change _ = halfNorm R S y ^ 2 * (12/Real.log P * meanScale x P R K)
  field_simp
  ring

end Ptwo.Bil
