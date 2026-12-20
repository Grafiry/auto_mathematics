import Ptwo.CellMassCapacity

/-!
# Exact allocation between odd and even indices

At d retain the smaller of its assigned mass and its quota. Put the
rest at 2d. The combined quota is sufficient by the scalar comparison.
This splitting uses no division by a possibly zero combined capacity.
-/

noncomputable section
open Finset
namespace Ptwo.CellMass

def pack (f : ℕ → ℝ → ℝ) (r c β R : ℝ) (d : ℕ) : ℝ :=
  if 2 ∣ d then
    β * f (d/2) r - min (β * f (d/2) r) (quota c R (d/2))
  else min (β * f d r) (quota c R d)

def selected (S : Finset ℕ) (g : ℕ → ℝ) := S.filter fun d => 0 < g d

variable {j : ℝ → ℝ} {a c κ β R r y : ℝ} {d q : ℕ} {S : Finset ℕ} {f : ℕ → ℝ → ℝ}

theorem pack_odd (h : State j (below y) a r S f) (hd : d ∈ S) :
    pack f r c β R d = min (β*f d r) (quota c R d) := by
  exact ite_eq_right (h.odd d hd)

theorem pack_even (f : ℕ → ℝ → ℝ) (r c β R : ℝ) (d : ℕ) :
    pack f r c β R (2*d) = β*f d r - min (β*f d r) (quota c R d) := by
  rw [pack, ite_eq_left (dvd_mul_right _ _), Nat.mul_div_cancel_left d (by decide : 0 < 2)]

theorem pack_sum (h : State j (below y) a r S f) (hd : d ∈ S) (c β R : ℝ) :
    pack f r c β R d + pack f r c β R (2*d) = β*f d r := by
  rw [pack_odd h hd, pack_even, add_sub_cancel]

theorem pack_pos (hj : Profile j) (h : State j (below y) a r S f) (hr : 0 < r)
    (hc : 0 ≤ c) (hb : 0 < β) (hR : 1 ≤ R) : 0 < pack f r c β R 1 := by
  rw [pack_odd h h.one, h.first]
  exact lt_min (mul_pos hb (F_pos hj (T_pos _) hr)) (quota_one_pos hc hR)

theorem pack_nonneg (h : State j (below y) a r S f) (hc : 0 ≤ c) (hb : 0 < β) (R : ℝ)
    (hd : d ∈ adjoin 2 S) : 0 ≤ pack f r c β R d := by
  rcases mem_union.mp hd with hd|hd
  · rw [pack_odd h hd]
    exact le_min (mul_nonneg hb.le (h.nn d hd _)) (quota_nonneg hc _ _)
  · obtain ⟨k,_,rfl⟩ := mem_image.mp hd
    rw [pack_even]
    exact sub_nonneg.mpr (min_le_left _ _)

theorem pack_le (hj : Profile j) (h : State j (below y) a r S f)
    (hc : 0 ≤ c) (hb : 0 < β) (hscale : lam*r + κ ≤ Real.log R)
    (hs : Capacity j c κ β) (hd : d ∈ adjoin 2 S) :
    pack f r c β R d ≤ quota c R d := by
  rcases mem_union.mp hd with hd|hd
  · rw [pack_odd h hd]
    exact min_le_right _ _
  · obtain ⟨k,hk,rfl⟩ := mem_image.mp hd
    have he := pair_quota hj h hc hb hscale hs hk
    rw [pack_even]
    rcases le_total (β*f k r) (quota c R k) with hq|hq
    · rw [min_eq_left hq, sub_self]
      exact quota_nonneg hc _ _
    · rw [min_eq_right hq]
      linarith only [he]

theorem selected_J {g : ℕ → ℝ} (hg : ∀ d ∈ S, 0 ≤ g d) (q : ℕ) :
    Gram.J (selected S g) g q = Gram.J S g q := by
  unfold Gram.J selected
  rw [sum_filter, sum_filter, sum_filter]
  congr 1
  refine sum_congr rfl fun d hd => ?_
  rcases (hg d hd).eq_or_lt with h|h
  · simp [← h]
  · rw [ite_eq_left h]

theorem pack_marg (h : State j (below y) a r S f)
    (hc : 0 ≤ c) (hb : 0 < β) (R : ℝ) (hq : q.Coprime 2) :
    let g := pack f r c β R
    Gram.J (selected (adjoin 2 S) g) g q = β * marg S f q r := by
  intro g
  rw [selected_J (fun _ hd => pack_nonneg h hc hb R hd), J_adjoin (by decide) h.odd hq]
  unfold marg Gram.J
  rw [mul_left_comm β]
  congr 1
  rw [mul_sum]
  exact sum_congr rfl fun _ hd => pack_sum h (mem_filter.mp hd).1 c β R

theorem adjoin_support (h : State j (below y) a r S f) (hy : 3 ≤ y)
    (hd : d ∈ adjoin 2 S) :
    Squarefree d ∧ ∀ q ∈ d.primeFactors, (q:ℝ) < y := by
  rcases mem_union.mp hd with hd|hd
  · exact ⟨h.sf d hd, fun q hq => (mem_below.mp (h.supp d hd q hq)).1⟩
  obtain ⟨k,hk,rfl⟩ := mem_image.mp hd
  have hcop := Nat.prime_two.coprime_iff_not_dvd.mpr (h.odd k hk)
  refine ⟨(Nat.squarefree_mul hcop).mpr ⟨Nat.prime_two.prime.squarefree,h.sf k hk⟩,?_⟩
  intro q hq
  rw [Nat.primeFactors_mul (by decide : (2:ℕ) ≠ 0) (h.sf k hk).ne_zero,
    Nat.prime_two.primeFactors, mem_union, mem_singleton] at hq
  rcases hq with hq|hq
  · subst q
    norm_num
    linarith
  · exact (mem_below.mp (h.supp k hk q hq)).1

end Ptwo.CellMass
