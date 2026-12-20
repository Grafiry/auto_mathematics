import Ptwo.BilDen

/-! Weighted counting in a fixed reduced-denominator fibre. After choosing
the common retained factor r and one of the two exclusive parts v, the
remaining common factor indexes the fibre injectively. -/
noncomputable section
open Finset
open scoped BigOperators
namespace Ptwo.Bil
open Local

def gcdPart (i : Trip) := Nat.gcd i.1.1 i.1.2
def exclusive (i : Trip) := left i.1.1 i.1.2
def commonRest (i : Trip) := gcdPart i / i.2

lemma div_count {d : ℕ} (hd : Squarefree d) :
    (d.divisors.card:ℝ) = (2:ℝ)^d.primeFactors.card := by
  have h := convolution (fun _ ↦ 1) (fun _ ↦ 1) hd
  simpa [euler,one_add_one_eq_two] using h

lemma assignments {k : ℕ} (hk : Squarefree k) :
    ∑ r ∈ k.divisors, ((k/r).divisors.card:ℝ) = (3:ℝ)^k.primeFactors.card := by
  have h := convolution (fun _ ↦ 1) (fun _ ↦ 2) hk
  calc
    _ = ∑ r ∈ k.divisors, (2:ℝ)^(k/r).primeFactors.card :=
      sum_congr rfl fun r hr ↦ div_count
        (hk.squarefree_of_dvd (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hr)))
    _ = _ := by simpa [euler,show (1:ℝ)+2 = 3 by norm_num] using h

variable {S : Finset ℕ} {R : ℝ} {k r v : ℕ} {i j : Trip}

lemma commonRest_mul (hi : i ∈ triples S) : i.2 * commonRest i = gcdPart i :=
  Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors (mem_triples.mp hi).2)

lemma commonRest_pos (hi : i ∈ triples S) : 0 < commonRest i := by
  have h := (mem_triples.mp hi).2
  exact Nat.div_pos (Nat.divisor_le h) (Nat.pos_of_mem_divisors h)

lemma mult_common (hS : Support S R) (hi : i ∈ triples S) : wt i ≤ i.2 * (commonRest i:ℝ) := by
  rw [← Nat.cast_mul,commonRest_mul hi]
  obtain ⟨⟨hd,hf⟩,hr⟩ := mem_triples.mp hi
  exact mult_le (hS.parts hd hf).sg hr

lemma product_key (hi : i ∈ triples S) :
    key i * i.2 * commonRest i ^ 2 = i.1.1 * i.1.2 := by
  unfold key den
  calc
    _ = core i.1.1 i.1.2 * (i.2 * commonRest i)^2 := by ring
    _ = _ := by rw [commonRest_mul hi]; exact Parts.core_gcd

lemma product_limit (hS : Support S R) (hi : i ∈ fiber S k) :
    (k:ℝ) * i.2 * (commonRest i:ℝ)^2 ≤ R^2 := by
  obtain ⟨hi,hk⟩ := mem_filter.mp hi
  obtain ⟨⟨hd,hf⟩,_⟩ := mem_triples.mp hi
  rw [← hk,← Nat.cast_pow,← Nat.cast_mul,← Nat.cast_mul,product_key hi,Nat.cast_mul,sq]
  exact mul_le_mul (hS _ hd).2 (hS _ hf).2 (by positivity)
    ((Nat.cast_nonneg _).trans (hS _ hd).2)

lemma identify (hS : Support S R) (hi : i ∈ triples S) (hj : j ∈ triples S)
    (hk : key i = key j) (hr : i.2 = j.2) (hv : exclusive i = exclusive j)
    (he : commonRest i = commonRest j) : i = j := by
  have hg : gcdPart i = gcdPart j := by
    rw [← commonRest_mul hi,← commonRest_mul hj,hr,he]
  have hl : i.1.1 = j.1.1 := by
    calc
      _ = exclusive i * gcdPart i := Parts.left_gcd.symm
      _ = exclusive j * gcdPart j := by rw [hv,hg]
      _ = _ := Parts.left_gcd
  have hp := hS.pos (mem_triples.mp hi).1.1
  have hf : i.1.2 = j.1.2 := by
    apply Nat.mul_left_cancel hp
    rw [← product_key hi,hk,hr,he,product_key hj,hl]
  exact Sigma.ext (Prod.ext hl hf) (heq_of_eq hr)

private lemma slice_bound (hS : Support S R) (hk : 0 < k) (A : Finset Trip)
    (hA : ∀ i ∈ A, i ∈ fiber S k ∧ i.2 = r ∧ exclusive i = v) :
    ∑ i ∈ A, wt i ≤ R^2 / k := by
  by_cases hs : A.Nonempty
  · obtain ⟨m,hm,hmax⟩ := A.exists_max_image commonRest hs
    have hm' := (hA m hm).1
    have hsub : ∀ i ∈ A, i ∈ triples S := fun i hi ↦ (mem_filter.mp (hA i hi).1).1
    have hcard : A.card ≤ commonRest m := by
      have h : A.card ≤ (Icc 1 (commonRest m)).card := by
        apply card_le_card_of_injOn commonRest
        · intro i hi
          exact mem_Icc.mpr ⟨commonRest_pos (hsub i hi),hmax i hi⟩
        · intro i hi j hj he
          obtain ⟨hi',hi₁,hi₂⟩ := hA i hi
          obtain ⟨hj',hj₁,hj₂⟩ := hA j hj
          exact identify hS (hsub i hi) (hsub j hj)
            ((mem_filter.mp hi').2.trans (mem_filter.mp hj').2.symm)
            (hi₁.trans hj₁.symm) (hi₂.trans hj₂.symm) he
      simpa using h
    calc
      _ ≤ ∑ _i ∈ A, (m.2:ℝ) * commonRest m := by
        apply sum_le_sum
        intro i hi
        refine (mult_common hS (hsub i hi)).trans ?_
        rw [(hA i hi).2.1,(hA m hm).2.1]
        exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hmax i hi)) (by positivity)
      _ ≤ (commonRest m:ℝ) * (m.2 * (commonRest m:ℝ)) := by
        rw [sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (by positivity)
      _ ≤ _ := by
        rw [le_div_iff₀ (by positivity : 0 < (k:ℝ))]
        exact le_trans (le_of_eq (by ring)) (product_limit hS hm')
  · rw [not_nonempty_iff_eq_empty.mp hs,sum_empty]
    positivity

theorem fiber_mass (hS : Support S R) (hk : k ∈ keys S) :
    (∑ i ∈ fiber S k, wt i) ≤ (3:ℝ)^k.primeFactors.card * (R^2/k) := by
  have hK := (hS.keys k hk).1
  have hk0 := Nat.pos_of_ne_zero hK.ne_zero
  have hR : ∀ i ∈ fiber S k, i.2 ∈ k.divisors := by
    intro i hi
    rw [Nat.mem_divisors,← (mem_filter.mp hi).2]
    exact ⟨dvd_mul_left _ _,(by rw [(mem_filter.mp hi).2]; exact hK.ne_zero)⟩
  rw [← sum_fiberwise_of_maps_to (g := fun i : Trip ↦ i.2) hR wt,
    ← assignments hK,sum_mul]
  apply sum_le_sum
  intro r hr
  have hr0 := Nat.pos_of_mem_divisors hr
  let A := (fiber S k).filter (fun i ↦ i.2 = r)
  have hv : ∀ i ∈ A, exclusive i ∈ (k/r).divisors := by
    intro i hi
    obtain ⟨hi',he⟩ := mem_filter.mp hi
    have hkr : 0 < k/r := Nat.div_pos (Nat.divisor_le hr) hr0
    refine Nat.mem_divisors.mpr ⟨?_,hkr.ne'⟩
    rw [← (mem_filter.mp hi').2,key,den,he,Nat.mul_div_cancel _ hr0]
    exact dvd_mul_right _ _
  rw [← sum_fiberwise_of_maps_to hv wt]
  have heq : ((k/r).divisors.card:ℝ) * (R^2/k) =
      ∑ _v ∈ (k/r).divisors, R^2/k := by rw [sum_const,nsmul_eq_mul]
  rw [heq]
  apply sum_le_sum
  intro v _
  apply slice_bound (r:=r) (v:=v) hS hk0
  intro i hi
  obtain ⟨hi',he⟩ := mem_filter.mp hi
  exact ⟨(mem_filter.mp hi').1, (mem_filter.mp hi').2, he⟩

end Ptwo.Bil
