import Ptwo.LocalMoments

/-! The key row computation uses all positive f, dropping squarefreeness.
The local multiplier has mean exactly one. Its summatory function and
error satisfy recurrences indexed by the prime factors of d. -/
noncomputable section
open Finset
open scoped BigOperators
namespace Ptwo.Local
open Trig

def rowSum (d M : ℕ) : ℝ := ∑ f ∈ Icc 1 M, (f:ℝ)^2 * row d f
def grow (p : ℕ) : ℝ := 2 + 2 / (p:ℝ) + 1/(p:ℝ)^2
def growth (d : ℕ) : ℝ := euler grow d

lemma grow_pos (p : ℕ) : 0 < grow p := by unfold grow; positivity
lemma growth_pos (d : ℕ) : 0 < growth d := by
  unfold growth euler
  exact prod_pos fun p _ ↦ grow_pos p
lemma rowSum_nonneg (d M : ℕ) : 0 ≤ rowSum d M :=
  sum_nonneg fun f _ ↦ mul_nonneg (sq_nonneg (f:ℝ)) (row_nonneg d f)

lemma rowSum_one (M : ℕ) : rowSum 1 M = (M:ℝ)*(M+1)*(2*M+1)/6 := by
  unfold rowSum
  induction M with
  | zero => simp
  | succ M ih =>
    rw [sum_Icc_succ_top (by omega), ih]
    simp only [row,euler,Nat.primeFactors_one,prod_empty,Nat.cast_add_one]
    ring

lemma row_pmul {p d : ℕ} (hp : p.Prime) (hcp : p.Coprime d) (j : ℕ) :
    row d (p*j) = row d j := by
  unfold row euler
  apply prod_congr rfl
  intro r hr
  obtain ⟨hr',hrd,_⟩ := Nat.mem_primeFactors.mp hr
  have hnp : ¬r ∣ p := fun h ↦ hp.coprime_iff_not_dvd.mp hcp
    ((Nat.prime_dvd_prime_iff_eq hr' hp).mp h ▸ hrd)
  simp only [hr'.dvd_mul,or_iff_right hnp]

lemma rowSum_multiples {p d : ℕ} (hp : p.Prime) (hcp : p.Coprime d) (M : ℕ) :
    (∑ f ∈ Icc 1 M with p ∣ f, (f:ℝ)^2 * row d f) = (p:ℝ)^2 * rowSum d (M/p) := by
  rw [rowSum,mul_sum]
  symm
  refine sum_nbij' (fun j ↦ p*j) (fun f ↦ f/p) ?_ ?_ ?_ ?_ ?_
  · intro j hj
    obtain ⟨hlo,hhi⟩ := mem_Icc.mp hj
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hp.pos hlo,?_⟩, dvd_mul_right _ _⟩
    rw [mul_comm]
    exact (Nat.le_div_iff_mul_le hp.pos).mp hhi
  · intro f hf
    obtain ⟨hI,hdvd⟩ := mem_filter.mp hf
    obtain ⟨hlo,hhi⟩ := mem_Icc.mp hI
    exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hlo hdvd) hp.pos, Nat.div_le_div_right hhi⟩
  · exact fun j _ ↦ Nat.mul_div_cancel_left _ hp.pos
  · exact fun f hf ↦ Nat.mul_div_cancel' (mem_filter.mp hf).2
  · intro j _
    rw [Nat.cast_mul, row_pmul hp hcp]
    ring

lemma rowSum_step {p d : ℕ} (hp : p.Prime) (hd : Squarefree d)
    (hcp : p.Coprime d) (M : ℕ) :
    rowSum (p*d) M = factor p * rowSum d M - p*((p:ℝ)+1)*rowSum d (M/p) := by
  have hp' : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  have he : (p:ℝ)*(p+1)*rowSum d (M/p) =
      (1+1/(p:ℝ)) * ∑ f ∈ Icc 1 M with p ∣ f, (f:ℝ)^2 * row d f := by
    rw [rowSum_multiples hp hcp M]
    field_simp
  rw [he,rowSum,rowSum,sum_filter,mul_sum,mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro f _
  unfold row euler
  rw [sf_prod _ hp hd hcp]
  by_cases h : p ∣ f <;> simp only [h,↓reduceIte,factor] <;> ring

lemma floor_div {t : ℝ} (ht : 0 ≤ t) {p : ℕ} (hp : 0 < p) : ⌊t/(p:ℝ)⌋₊ = ⌊t⌋₊ / p := by
  have hp' : 0 < (p:ℝ) := by exact_mod_cast hp
  apply le_antisymm
  · apply (Nat.le_div_iff_mul_le hp).mpr
    apply Nat.le_floor
    rw [Nat.cast_mul]
    exact (le_div_iff₀ hp').mp (Nat.floor_le (by positivity))
  · apply Nat.le_floor
    rw [le_div_iff₀ hp',← Nat.cast_mul]
    exact (Nat.cast_le.mpr (Nat.div_mul_le_self _ _)).trans (Nat.floor_le ht)

private lemma rowSum_error_one {t : ℝ} (ht : 0 ≤ t) :
    |rowSum 1 ⌊t⌋₊ - t^3/3| ≤ 2/3*t^2 := by
  let n := ⌊t⌋₊
  have hnt : (n:ℝ) ≤ t := Nat.floor_le ht
  have htn : t < (n:ℝ)+1 := Nat.lt_floor_add_one t
  have hn0 : 0 ≤ (n:ℝ) := by positivity
  rw [rowSum_one,abs_le]
  constructor
  · by_cases h : t ≤ 1
    · have ht3 : t^3 ≤ t^2 := pow_le_pow_of_le_one ht h (by norm_num)
      have hn : 0 ≤ (n:ℝ)*(n+1)*(2*n+1) := by positivity
      linarith [sq_nonneg t]
    have he : (t-1)*t*(2*t-1) ≤ (n:ℝ)*(n+1)*(2*n+1) := by
      have hn : 0 ≤ t-1 := by linarith
      gcongr <;> linarith
    nlinarith
  · have hb : (n:ℝ) ≤ (n:ℝ)^2 := by
      by_cases h : n = 0
      · simp [h]
      · exact le_self_pow₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h) (by norm_num)
    have h2 := pow_le_pow_left₀ hn0 hnt 2
    have h3 := pow_le_pow_left₀ hn0 hnt 3
    linarith

lemma rowSum_error {d : ℕ} (hd : Squarefree d) :
    ∀ t : ℝ, 0 ≤ t → |rowSum d ⌊t⌋₊ - t^3/3| ≤ (2/3)*growth d*t^2 := by
  refine sf_induction (P := fun k ↦ ∀ t : ℝ, 0 ≤ t →
    |rowSum k ⌊t⌋₊ - t^3/3| ≤ (2/3)*growth k*t^2) ?_ ?_ d hd
  · intro t ht
    simpa [growth,euler] using rowSum_error_one ht
  · intro p d hp hd hcp ih t ht
    have hp0 : 0 < (p:ℝ) := by exact_mod_cast hp.pos
    have hA : 0 ≤ factor p := by unfold factor; positivity
    have hB : 0 ≤ (p:ℝ)*(p+1) := by positivity
    have hmean : factor p * (t^3/3) - p*((p:ℝ)+1)*((t/p)^3/3) = t^3/3 := by
      unfold factor
      field_simp
      ring
    have he : rowSum (p*d) ⌊t⌋₊ - t^3/3 =
        factor p * (rowSum d ⌊t⌋₊ - t^3/3) -
          p*((p:ℝ)+1) * (rowSum d ⌊t/p⌋₊ - (t/p)^3/3) := by
      rw [rowSum_step hp hd hcp, floor_div ht hp.pos]
      linear_combination hmean
    rw [he]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg hA,abs_of_nonneg hB]
    refine (add_le_add (mul_le_mul_of_nonneg_left (ih t ht) hA)
      (mul_le_mul_of_nonneg_left (ih (t/p) (by positivity)) hB)).trans_eq ?_
    unfold growth euler
    rw [sf_prod _ hp hd hcp]
    unfold grow factor
    field_simp
    ring

end Ptwo.Local
