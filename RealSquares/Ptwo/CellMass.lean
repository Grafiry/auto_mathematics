import Ptwo.CellMassPack

/-!
# Smaller admissible measure for the marked primes

The construction is deterministic. It uses the profile identity, the
upper shift for odd primes, and the explicit scalar capacity check at
2. The joint marginal lower bound has coefficient exactly one.
-/

noncomputable section
open Finset
namespace Ptwo.CellMass

variable {j : ℝ → ℝ} {c κ β R r y : ℝ}

theorem odd_coprime {q : ℕ} (hp : q.Prime) (hq : 3 ≤ q) : q.Coprime 2 :=
  (Nat.coprime_primes hp Nat.prime_two).mpr (by omega)

theorem enclosure_of_state (hj : Profile j) (hy : 3 ≤ y) (hr : 0 < r)
    (hc : 0 ≤ c) (hb : 0 < β) (hR : 1 ≤ R) (hscale : lam*r + κ ≤ Real.log R)
    (hs : Capacity j c κ β) {S : Finset ℕ} {f : ℕ → ℝ → ℝ}
    (h : State j (below y) (T y) r S f) :
    Enclosure j y r c β R (selected (adjoin 2 S) (pack f r c β R)) (pack f r c β R) := by
  let g := pack f r c β R
  let S' := selected (adjoin 2 S) g
  have hsub : S' ⊆ adjoin 2 S := filter_subset _ _
  have hpos : ∀ d ∈ S', 0 < g d := fun _ hd => (mem_filter.mp hd).2
  have hsf : ∀ d ∈ S', Squarefree d := fun _ hd => (adjoin_support h hy (hsub hd)).1
  have hq : ∀ d ∈ S', g d ≤ quota c R d :=
    fun _ hd => pack_le hj h hc hb hscale hs (hsub hd)
  have hsize : ∀ d ∈ S', (d:ℝ) ≤ R :=
    fun d hd => quota_size (zero_lt_one.trans_le hR) ((hpos d hd).trans_le (hq d hd))
  have he (q : ℕ) (hcop : q.Coprime 2) : Gram.J S' g q = β * marg S f q r :=
    pack_marg h hc hb R hcop
  refine ⟨mem_filter.mpr ⟨mem_union_left _ h.one,pack_pos hj h hr hc hb hR⟩,
    hpos,hsf,hsize,fun _ hd => (adjoin_support h hy (hsub hd)).2,?_,?_,?_,?_,?_⟩
  · intro d hd
    exact (hq d hd).trans_eq (quota_eq (Nat.pos_of_ne_zero (hsf d hd).ne_zero) (hsize d hd))
  · have h₁ := he 1 (Nat.coprime_one_left _)
    rw [h.stats.total r le_rfl] at h₁
    simpa [Gram.J,Gram.G] using h₁
  · intro q hp h₃ hlt
    rw [he q (odd_coprime hp h₃)]
    exact mul_le_mul_of_nonneg_left (h.stats.lower q (mem_below.mpr ⟨hlt,hp⟩) h₃ r le_rfl) hb.le
  · intro q hp h₃ hlt
    rw [he q (odd_coprime hp h₃), mul_assoc]
    exact mul_le_mul_of_nonneg_left (h.stats.upper q (mem_below.mpr ⟨hlt,hp⟩) h₃ r le_rfl) hb.le
  · intro q v hp hv hne hq₃ hv₃ hql hvl
    have hcop := (odd_coprime hp hq₃).mul_left (odd_coprime hv hv₃)
    have hpair := h.stats.pair q (mem_below.mpr ⟨hql,hp⟩) v (mem_below.mpr ⟨hvl,hv⟩)
      hne hq₃ hv₃ r le_rfl
    rw [show Gram.Hpair S' g q v = Gram.J S' g (q*v) by
      rw [Gram.J, Gram.Hpair, Nat.cast_mul], he _ hcop, sub_sub]
    exact mul_le_mul_of_nonneg_left hpair hb.le

theorem measure_of_shift (hj : Profile j) (hlog : ShiftOK) (hy : 3 ≤ y) (hr : 0 < r)
    (hc : 0 ≤ c) (hb : 0 < β) (hR : 1 ≤ R) (hscale : lam*r + κ ≤ Real.log R)
    (hs : Capacity j c κ β) :
    ∃ S g, Enclosure j y r c β R S g := by
  obtain ⟨S,f,h⟩ := odd_state hj hlog hy r
  exact ⟨_,_,enclosure_of_state hj hy hr hc hb hR hscale hs h⟩

theorem measure (hj : Profile j) (hr : Rosser23) (ha : AxlerProduct)
    (hy : 3 ≤ y) (hL : 0 < r) (hc : 0 ≤ c) (hβ : 0 < β) (_hκ : 0 ≤ κ)
    (hR : 1 ≤ R) (hscale : lam*r+κ ≤ Real.log R) (hs : Capacity j c κ β) :
    ∃ S g, Enclosure j y r c β R S g :=
  measure_of_shift hj (shift_ok hr ha) hy hL hc hβ hR hscale hs

theorem bilinear_measure (hj : Profile j) (hr : Rosser23) (ha : AxlerProduct)
    (hy : 3 ≤ y) (hL : 0 < r) (hR : 1 ≤ R) (hscale : lam*r ≤ Real.log R) :
    ∃ S g, Enclosure j y r 0 1 R S g :=
  measure hj hr ha hy hL le_rfl zero_lt_one le_rfl hR (by simpa using hscale)
    (capacity_zero hj le_rfl)

end Ptwo.CellMass
