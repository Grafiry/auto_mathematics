import Ptwo.TrigSift

/-! Fourier expansion of the signed Ramanujan basis by adding one prime
at a time. The recurrence deletes exactly the modes with that common
prime factor. -/
noncomputable section
open Filter Finset MeasureTheory Real
open scoped BigOperators Topology ComplexConjugate
namespace Ptwo.Trig

def avg (x : ℝ) (a : ℕ) (f : ℕ → ℝ) : ℝ :=
  (a:ℝ)/H x * ∑ m ∈ band x with a ∣ m, w x m * f (m/a)

@[simp] lemma ram_one (m : ℕ) : ram 1 m = 1 := by simp [ram]

lemma ram_mul {p d : ℕ} (hp : p.Prime) (hd : Squarefree d) (hcp : p.Coprime d) (m : ℕ) :
    ram (p*d) m = (if p ∣ m then 1-(p:ℝ) else 1) * ram d m :=
  sf_prod _ hp hd hcp

lemma ram_of_coprime {p d : ℕ} (hp : p.Prime) (hcp : p.Coprime d) (m : ℕ) :
    ram d (p*m) = ram d m := by
  apply prod_congr rfl
  intro r hr
  obtain ⟨hr',hrd,_⟩ := Nat.mem_primeFactors.mp hr
  have hnp : ¬r ∣ p := fun h ↦ hp.coprime_iff_not_dvd.mp hcp
    ((Nat.prime_dvd_prime_iff_eq hr' hp).mp h ▸ hrd)
  simp only [hr'.dvd_mul, or_iff_right hnp]

lemma avg_ram_step (x : ℝ) {p d : ℕ} (hp : p.Prime) (hd : Squarefree d)
    (hcp : p.Coprime d) (a : ℕ) :
    avg x a (ram (p*d)) = avg x a (ram d) - avg x (a*p) (ram d) := by
  have hsub : {m ∈ band x | a*p ∣ m} = {m ∈ {n ∈ band x | a ∣ n} | p ∣ m/a} := by
    ext m
    simp only [mem_filter]
    exact ⟨fun h ↦ ⟨⟨h.1, (dvd_mul_right a p).trans h.2⟩,
      (Nat.dvd_div_iff_mul_dvd ((dvd_mul_right a p).trans h.2)).mpr h.2⟩,
      fun h ↦ ⟨h.1.1, (Nat.dvd_div_iff_mul_dvd h.1.2).mp h.2⟩⟩
  unfold avg
  rw [hsub,sum_filter (s := {n ∈ band x | a ∣ n}),mul_sum,mul_sum,mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro m hm
  rw [ram_mul hp hd hcp, Nat.cast_mul]
  by_cases hu : p ∣ m/a
  · have hnd : ram d (m/a) = ram d (m/(a*p)) := by
      rw [← Nat.div_div_eq_div_mul, ← ram_of_coprime hp hcp ((m/a)/p),
        Nat.mul_div_cancel' hu]
    rw [hnd]
    simp only [hu,↓reduceIte]
    ring
  · simp [hu]

lemma pair_cancel (X H a : ℝ) {p : ℕ} (hp : p.Prime) (n : ℕ) :
    pair X H (a*p) (p*n) = pair X H a n := by
  have hp' : (p:ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have he : ((p*n:ℕ):ℝ) / (a*p) = (n:ℝ)/a := by
    rw [Nat.cast_mul,mul_comm (p:ℝ),mul_div_mul_right _ _ hp']
  simp only [pair, Nat.mul_eq_zero, hp.ne_zero, false_or, he]

lemma reduced_pair_step {X H : ℝ} (hh : 0 < H) {a p d : ℕ} (ha : 0 < a)
    (hp : p.Prime) (hd : Squarefree d) (hcp : p.Coprime d) :
    reduced (p*d) (pair X H ((a:ℝ)*↑(p*d))) =
    reduced d (pair X H (↑(a*p)*(d:ℝ))) - reduced d (pair X H ((a:ℝ)*d)) := by
  have hd' := Nat.pos_of_ne_zero hd.ne_zero
  have hp' := hp.pos
  have hi := (pair_sum X H ((a:ℝ)*d*p) hh (by positivity)).1
  have ht := reduced_prime hp hcp hi (pair_cancel X H ((a:ℝ)*d) hp)
  rw [Nat.cast_mul,Nat.cast_mul, show (a:ℝ)*(p*d) = (a:ℝ)*d*p by ring,
    show (a:ℝ)*p*d = (a:ℝ)*d*p by ring]
  exact ht

theorem avg_ram {x : ℝ} (hx : 1 ≤ x) {d : ℕ} (hd : Squarefree d) :
    ∀ a : ℕ, 0 < a → (avg x a (ram d):ℂ) =
      (sign d:ℂ) * reduced d (pair (X x) (H x) ((a:ℝ)*d)) := by
  refine sf_induction (P := fun k ↦ ∀ a : ℕ, 0 < a → (avg x a (ram k):ℂ) =
    (sign k:ℂ) * reduced k (pair (X x) (H x) ((a:ℝ)*k))) ?_ ?_ d hd
  · intro a ha
    have hh := H_pos hx
    have ha' : 0 < (a:ℝ) := by exact_mod_cast ha
    simp only [avg,ram_one,mul_one,sign,Nat.primeFactors_one,prod_empty,
      Complex.ofReal_one,one_mul,reduced_one,Nat.cast_one]
    exact (lattice_poisson hx ha).trans (pair_sum (X x) (H x) a hh ha').2.symm
  · intro p d hp hd hcp ih a ha
    have hsg : sign (p*d) = -sign d := by
      unfold sign
      rw [sf_prod _ hp hd hcp,neg_one_mul]
    rw [avg_ram_step x hp hd hcp, Complex.ofReal_sub, ih a ha, ih _ (Nat.mul_pos ha hp.pos),
      reduced_pair_step (H_pos hx) ha hp hd hcp,hsg,Complex.ofReal_neg]
    ring

/-- The positive-frequency series, extended by zero on nonreduced indices. -/
def freq (x : ℝ) (a d n : ℕ) : ℂ :=
  if d.Coprime n ∧ n ≠ 0 then mode (X x) (H x) ((n:ℝ)/((a:ℝ)*d)) else 0

def waveSum (x : ℝ) (a d : ℕ) : ℂ := ∑' n, freq x a d n

lemma summable_freq {x : ℝ} (hx : 1 ≤ x) {a d : ℕ} (ha : 0 < a) (hd : 0 < d) :
    Summable (freq x a d) := by
  have hs := summable_mode (X x) (H x) ((a:ℝ)*d) 0 (H_pos hx) (by positivity)
  have hs' := hs.comp_injective (Int.ofNat_injective)
  convert! hs'.indicator {n : ℕ | d.Coprime n ∧ n ≠ 0} using 1
  ext n
  simp [freq, Set.indicator]

lemma reduced_pair_decomp {x : ℝ} (hx : 1 ≤ x) {a d : ℕ} (ha : 0 < a) (hd : 0 < d) :
    reduced d (pair (X x) (H x) ((a:ℝ)*d)) =
    (if d = 1 then 1 else 0) + waveSum x a d + conj (waveSum x a d) := by
  have he : ∀ n, sieve d (pair (X x) (H x) ((a:ℝ)*d)) n =
      (if n = 0 then (if d = 1 then (1:ℂ) else 0) else 0) +
        freq x a d n + conj (freq x a d n) := by
    intro n
    by_cases hn : n = 0
    · simp [hn,sieve,pair,freq]
    · by_cases hdn : d.Coprime n
      · simp only [sieve,pair,freq,ite_eq_left hdn,ite_eq_right hn,
          ite_eq_left (And.intro hdn hn),zero_add]
      · simp only [sieve,freq,ite_eq_right hdn,ite_eq_right hn,
          ite_eq_right (show ¬ (d.Coprime n ∧ n ≠ 0) from fun h ↦ hdn h.1),
          map_zero,add_zero]
  have hz := (hasSum_ite_eq (0:ℕ) (if d = 1 then (1:ℂ) else 0)).summable
  have hf := summable_freq hx ha hd
  have hc : Summable (fun n ↦ conj (freq x a d n)) := by
    apply Summable.of_norm
    simpa using hf.norm
  unfold reduced waveSum
  simp_rw [he]
  rw [(hz.add hf).tsum_add hc,hz.tsum_add hf,tsum_ite_eq,Complex.conj_tsum]

def diag (d : ℕ) : ℝ := if d = 1 then 1 else 0

theorem avg_ram_exact {x : ℝ} (hx : 1 ≤ x) {a d : ℕ} (ha : 0 < a) (hd : Squarefree d) :
    (avg x a (ram d):ℂ) = (diag d:ℂ) +
      (sign d:ℂ) * (waveSum x a d + conj (waveSum x a d)) := by
  rw [avg_ram hx hd a ha, reduced_pair_decomp hx ha (Nat.pos_of_ne_zero hd.ne_zero)]
  by_cases he : d = 1
  · simp [he,diag,sign,add_assoc]
  · simp [he,diag]

end Ptwo.Trig
