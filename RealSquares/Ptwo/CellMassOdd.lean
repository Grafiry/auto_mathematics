import Ptwo.CellMassMarginal

/-!
# Construction and domination on the odd squarefree integers

The recursion is finite over the primes below the prescribed real
cutoff. On every admitted odd squarefree index d, the pointwise cap
is F(T₃,r−log(d)/λ)/φ(d). The prime-product bound is used only for
the inequality log(p)/λ ≤ T_p on the new odd prime.
-/

noncomputable section
open Finset
namespace Ptwo.CellMass

variable {j : ℝ → ℝ} {S : Finset ℕ} {f : ℕ → ℝ → ℝ} {R r y : ℝ} {p d n : ℕ}

theorem lam_pos : 0 < lam := by norm_num [lam]
theorem lam_ge_one : 1 ≤ lam := by norm_num [lam]

theorem cap_step (hj : Profile j) (h : State j (below p) (T p) R S f)
    (hp : p.Prime) (hlog : Real.log p ≤ lam * T p) (hd : d ∈ S) (hr : r ≤ R) (n : ℕ) :
    update n p f (p*d) r ≤ F j (T 3) (r-Real.log (p*d : ℕ)/lam)/(p*d).totient := by
  have hd₀ := Nat.pos_of_ne_zero (h.sf d hd).ne_zero
  have hcop := hp.coprime_iff_not_dvd.mpr (prime_fresh h hp d hd)
  have hc : 0 < (d.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hd₀
  have hp' : (Real.log p)/lam ≤ T p := by
    rw [div_le_iff₀ lam_pos, mul_comm]
    exact hlog
  have he : ((p*d).totient:ℝ) = d.totient * ((p:ℝ)-1) := by
    rw [Nat.totient_mul hcop, Nat.totient_prime hp, Nat.cast_mul, Nat.cast_sub hp.pos,
      Nat.cast_one, mul_comm]
  rw [update_new n hp.pos, he, Nat.cast_mul, Real.log_mul
    (by exact_mod_cast hp.ne_zero) (by exact_mod_cast hd₀.ne'), add_div, add_comm (Real.log p / lam)]
  exact gain_capacity hj hp (h.cont d hd) hc hp'
    (fun t ht => h.cap d hd t (ht.trans hr)) n

theorem state_step (hj : Profile j) (h : State j (below p) (T p) R S f)
    (hp : p.Prime) (hp₃ : 3 ≤ p) (hlog : Real.log p ≤ lam * T p) (hn : R ≤ n*T p) :
    State j (insert p (below p)) (right p) R (adjoin p S) (update n p f) := by
  have hs := prime_fresh h hp
  have hcop : ∀ d ∈ S, p.Coprime d := fun d hd => hp.coprime_iff_not_dvd.mpr (hs d hd)
  refine ⟨mem_union_left _ h.one, (update_old n hs h.one f).trans h.first,
    ?_, ?_, ?_, ?_, ?_, ?_, stats_step hj h hp hn⟩
  · intro d hd
    rcases mem_union.mp hd with hd|hd
    · exact h.sf d hd
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hd
    exact (Nat.squarefree_mul (hcop k hk)).mpr ⟨hp.prime.squarefree,h.sf k hk⟩
  · intro d hd
    rcases mem_union.mp hd with hd|hd
    · exact h.odd d hd
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hd
    have he := (Nat.coprime_primes Nat.prime_two hp).mpr (by omega)
    exact fun hdiv => h.odd k hk (he.dvd_mul_left.mp hdiv)
  · intro d hd q hq
    rcases mem_union.mp hd with hd|hd
    · exact mem_insert_of_mem (h.supp d hd q hq)
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hd
    rw [Nat.primeFactors_mul hp.ne_zero (h.sf k hk).ne_zero, hp.primeFactors,
      mem_union, mem_singleton] at hq
    exact mem_insert.mpr (hq.imp_right (h.supp k hk q))
  · intro d hd
    rcases mem_union.mp hd with hd|hd
    · rw [update_old n hs hd]
      exact h.cont d hd
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hd
    rw [update_new n hp.pos]
    exact gain_cont (T_pos _) (h.cont k hk) _ _
  · intro d hd t
    rcases mem_union.mp hd with hd|hd
    · rw [update_old n hs hd]
      exact h.nn d hd t
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hd
    rw [update_new n hp.pos]
    exact gain_nonneg (T_pos _) (right_gt hp).le (h.nn k hk) _ _
  · intro d hd t ht
    rcases mem_union.mp hd with hd|hd
    · rw [update_old n hs hd]
      exact h.cap d hd t ht
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hd
    exact cap_step hj h hp hlog hk ht n

def ShiftOK : Prop := ∀ p : ℕ, p.Prime → 3 ≤ p → Real.log p ≤ lam * T p

theorem shift_ok (hr : Rosser23) (ha : AxlerProduct) : ShiftOK :=
  fun p _ h => Product.log_le hr ha (by exact_mod_cast (show 2 < p from h))

private theorem nat_state (hj : Profile j) (hlog : ShiftOK) (R : ℝ) {N : ℕ} (hN : 3 ≤ N) :
    ∃ S f, State j (below N) (T N) R S f := by
  induction N, hN using Nat.le_induction with
  | base => exact ⟨_,_,by simpa using base_state hj R⟩
  | succ p hp₃ ih =>
    obtain ⟨S,f,h⟩ := ih
    have he : below ((p+1:ℕ):ℝ) = if p.Prime then insert p (below p) else below p := by
      rw [below, Nat.ceil_natCast, Nat.primesBelow_succ, below, Nat.ceil_natCast]
    by_cases hp : p.Prime
    · rw [he, ite_eq_left hp, Nat.cast_add, Nat.cast_one, next_cell hp]
      obtain ⟨n,hn⟩ := exists_nat_gt (R/T p)
      exact ⟨_,_,state_step hj h hp hp₃ (hlog p hp hp₃) ((div_lt_iff₀ (T_pos _)).mp hn).le⟩
    · rw [ite_eq_right hp] at he
      have ht : T ((p+1 : ℕ):ℝ) = T p := by rw [T, T, he]
      rw [he,ht]
      exact ⟨S,f,h⟩

theorem odd_state (hj : Profile j) (hlog : ShiftOK) (hy : 3 ≤ y) (R : ℝ) :
    ∃ S f, State j (below y) (T y) R S f := by
  have hN : 3 ≤ ⌈y⌉₊ := by exact_mod_cast hy.trans (Nat.le_ceil y)
  have he : below (⌈y⌉₊:ℝ) = below y := by rw [below, Nat.ceil_natCast]; rfl
  have ht : T (⌈y⌉₊:ℝ) = T y := by rw [T, T, he]
  simpa only [he,ht] using nat_state hj hlog R hN

end Ptwo.CellMass
