import SqrtBound.ReduceSigns
import SqrtBound.ReduceDyadic
import Mathlib.Tactic.FieldSimp

/-!
# Exact reindexing by the reduced ratio and the positive difference

The two original denominators are recovered from (d,r,s), so the image
sum introduces no extra multiplicity. For every fixed triple the positive
differences lie in one common interval, including the possible last
integer arising from the floor in HN/D.
-/

noncomputable section
open Finset
namespace RootSieve.Reduce

variable {M N H D : ℕ} {u : Triple} {q : Pair}

def splitPair (p : Pair) : Triple :=
  (Nat.gcd p.1 p.2, p.1 / Nat.gcd p.1 p.2, p.2 / Nat.gcd p.1 p.2)

def joinTriple (u : Triple) : Pair := (u.1*u.2.1, u.1*u.2.2)

def triples (N : ℕ) := (ns N).image splitPair

def group (N D : ℕ) := (triples N).filter (fun u => base N u.1 = D)

theorem join_split (p : Pair) : joinTriple (splitPair p) = p := by
  exact Prod.ext (Nat.mul_div_cancel' (Nat.gcd_dvd_left p.1 p.2))
    (Nat.mul_div_cancel' (Nat.gcd_dvd_right p.1 p.2))

theorem positive_reindex (ψ : ℝ → ℝ) (M N H : ℕ) (x : ℝ) :
    positiveTotal ψ M N H x =
      ∑ D ∈ bands N, ∑ u ∈ group N D, ‖positivePart ψ M H x (joinTriple u)‖ := by
  unfold group
  rw [sum_bands N (triples N) Prod.fst]
  unfold triples
  rw [sum_image (Function.LeftInverse.injective join_split).injOn]
  simp only [join_split, positiveTotal]

theorem valid_group (hN : 1 ≤ N) (hu : u ∈ group N D) : valid N D u := by
  obtain ⟨hu', hbase⟩ := mem_filter.mp hu
  obtain ⟨p, hp, rfl⟩ := mem_image.mp hu'
  obtain ⟨hn, hn'⟩ := mem_product.mp hp
  obtain ⟨h₁, h₂⟩ := mem_Ico.mp hn
  have hg : 1 ≤ Nat.gcd p.1 p.2 := Nat.gcd_pos_of_pos_left _ (hN.trans h₁)
  have hg' := Nat.gcd_le_left p.2 (hN.trans h₁)
  have hb : base N (Nat.gcd p.1 p.2) = D := hbase
  have h := base_range hN hg (by omega)
  rw [hb] at h
  refine ⟨h.1, h.2, ?_, ?_, Nat.coprime_div_gcd_div_gcd hg⟩
  · change (joinTriple (splitPair p)).1 ∈ box N
    rwa [join_split]
  · change (joinTriple (splitPair p)).2 ∈ box N
    rwa [join_split]

def gap (u : Triple) (q : Pair) : ℕ := q.1*u.2.2 - q.2*u.2.1

def diffRange (R : ℕ) := Icc 1 (2*R+1)

theorem pos_iff (hd : 1 ≤ u.1) (q : Pair) :
    q.2*(joinTriple u).1 < q.1*(joinTriple u).2 ↔ q.2*u.2.1 < q.1*u.2.2 := by
  change q.2*(u.1*u.2.1) < q.1*(u.1*u.2.2) ↔ _
  rw [Nat.mul_left_comm q.2 u.1, Nat.mul_left_comm q.1 u.1, Nat.mul_lt_mul_left hd]

theorem gap_mem (hD : 1 ≤ D) (hu : valid N D u)
    (hq : q ∈ positivePairs H (joinTriple u)) :
    gap u q ∈ diffRange (H*N/D) := by
  obtain ⟨hd, _, _, hs, _⟩ := hu
  obtain ⟨hq', hpos⟩ := mem_filter.mp hq
  have hq₁ := (mem_Icc.mp (mem_product.mp hq').1).2
  have hlow := Nat.sub_pos_of_lt ((pos_iff (hD.trans hd) q).mp hpos)
  have hh : q.1*u.2.2*D ≤ 2*(H*N) := by
    calc
      _ = q.1*(D*u.2.2) := by ring
      _ ≤ H*(2*N) := Nat.mul_le_mul hq₁
        ((Nat.mul_le_mul_right _ hd).trans (mem_Ico.mp hs).2.le)
      _ = _ := by ring
  have ht : H*N < (H*N/D+1)*D := Nat.lt_mul_of_div_lt (Nat.lt_succ_self _) hD
  have hbound : q.1*u.2.2 < 2*(H*N/D+1) := by
    apply Nat.lt_of_mul_lt_mul_right (a:=D)
    rw [Nat.mul_assoc 2]
    omega
  exact mem_Icc.mpr ⟨hlow, (Nat.sub_le _ _).trans (show q.1*u.2.2 ≤ 2*(H*N/D)+1 by omega)⟩

theorem gap_fiber (hd : 1 ≤ u.1) {k : ℕ} (hk : 1 ≤ k) (H : ℕ) :
    (positivePairs H (joinTriple u)).filter (fun q => gap u q = k) =
      (hs H).filter (fun q => q.1*u.2.2 = q.2*u.2.1 + k) := by
  ext q
  simp only [positivePairs, mem_filter, pos_iff hd, gap]
  constructor
  · rintro ⟨⟨hq, hp⟩, he⟩
    exact ⟨hq, by omega⟩
  · rintro ⟨hq, he⟩
    exact ⟨⟨hq, by omega⟩, by omega⟩

private theorem phase_eq {x : ℝ} {m d r s i j k : ℕ}
    (hm : 1 ≤ m) (hd : 1 ≤ d) (hr : 1 ≤ r) (hs : 1 ≤ s) (he : i*s = j*r+k) :
    x*i / ((m:ℝ)*(d*r)) - x*j / ((m:ℝ)*(d*s)) = x*k / ((m:ℝ)*(d*r*s)) := by
  have he' : (i:ℝ)*s = j*r+k := by exact_mod_cast he
  field_simp
  linear_combination x * he'

theorem core_eq_B (hD : 1 ≤ D) (hN : 1 ≤ N) (hu : valid N D u)
    {k : ℕ} (he : q.1*u.2.2 = q.2*u.2.1+k) (ψ : ℝ → ℝ) (M : ℕ) (x : ℝ) :
    core ψ M x (joinTriple u) q = B ψ M x (den u) k := by
  obtain ⟨hd, _, hr, hs, _⟩ := hu
  have hr' := Nat.pos_of_mul_pos_left (hN.trans (mem_Ico.mp hr).1)
  have hs' := Nat.pos_of_mul_pos_left (hN.trans (mem_Ico.mp hs).1)
  refine sum_congr rfl fun m hm => ?_
  simp only [cross, ← wave_sub, joinTriple, den, Nat.cast_mul]
  rw [phase_eq (mem_Icc.mp hm).1 (hD.trans hd) hr' hs' he]

theorem positive_differences (hD : 1 ≤ D) (hN : 1 ≤ N) (hu : valid N D u)
    (ψ : ℝ → ℝ) (M H : ℕ) (x : ℝ) :
    positivePart ψ M H x (joinTriple u) =
      ∑ k ∈ diffRange (H*N/D), (mult H u.2.1 u.2.2 k : ℂ) * B ψ M x (den u) k := by
  unfold positivePart
  rw [← sum_fiberwise_of_maps_to (g:=gap u) (t:=diffRange (H*N/D))
    (fun _ hq => gap_mem hD hu hq)]
  refine sum_congr rfl fun k hk => ?_
  rw [gap_fiber (hD.trans hu.1) (mem_Icc.mp hk).1]
  calc
    _ = ∑ _ ∈ (hs H).filter (fun q => q.1*u.2.2 = q.2*u.2.1+k), B ψ M x (den u) k :=
      sum_congr rfl fun _ hq => core_eq_B hD hN hu (mem_filter.mp hq).2 ψ M x
    _ = _ := by rw [sum_const, nsmul_eq_mul]; rfl

end RootSieve.Reduce
