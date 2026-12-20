import Ptwo.BilStrip

/-! An explicit bound for every subinterval of the reciprocal-phase sum.
It is obtained entirely from finite differences and elementary trigonometry. -/
noncomputable section
open Real Finset
open scoped BigOperators ComplexConjugate
namespace Ptwo.Bil
open Trig

variable {P s : ℝ} {a b : ℕ}

private lemma strip_sum (hp : 1 ≤ P) (hs : 0 < s) (hs' : s ≤ P)
    (ha : P ≤ (a:ℝ)) (hb : (b:ℝ) ≤ 2*P) (q : ℕ) :
    ‖∑ n ∈ Icc a b with ⌊rate (s^2*P) n⌋₊ = q, signal (s^2*P) n‖ ≤ 14*(P/s) := by
  let δ := s/(4*P)
  let r := rate (s^2*P)
  let z := signal (s^2*P)
  let I := (Icc a b).filter fun n ↦ ⌊r n⌋₊ = q
  let L := I.filter fun n ↦ r n < q+δ
  let J := I.filter fun n ↦ ¬r n < q+δ
  let U := J.filter fun n ↦ q+1-δ < r n
  let G := J.filter fun n ↦ ¬q+1-δ < r n
  have hp0 := zero_lt_one.trans_le hp
  have hδ : 0 < δ := by unfold δ; positivity
  have hI (n : ℕ) (hn : n ∈ I) : Located P n := located_interval ha hb (mem_filter.mp hn).1
  have hJ : J ⊆ I := filter_subset _ _
  have hG : G ⊆ I := (filter_subset _ _).trans hJ
  have hr (n : ℕ) (hn : n ∈ I) : (q:ℝ) ≤ r n ∧ r n < (q:ℝ)+1 := by
    rw [← (mem_filter.mp hn).2]
    exact ⟨Nat.floor_le (by unfold r rate; positivity),Nat.lt_floor_add_one _⟩
  have hl : ‖∑ n ∈ L, z n‖ ≤ 4.5*(P/s) := by
    apply near_strip hp hs hs' L (fun n hn ↦ hI n (mem_filter.mp hn).1) q
    intro n hn
    obtain ⟨hi,hl⟩ := mem_filter.mp hn
    exact ⟨(hr n hi).1,hl.le⟩
  have hu : ‖∑ n ∈ U, z n‖ ≤ 4.5*(P/s) := by
    apply near_strip hp hs hs' U (fun n hn ↦ hI n (hJ (mem_filter.mp hn).1)) (q+1-δ)
    intro n hn
    obtain ⟨hj,hu⟩ := mem_filter.mp hn
    exact ⟨hu.le,by exact (hr n (hJ hj)).2.le.trans_eq (sub_add_cancel _ _).symm⟩
  have hg (n : ℕ) (hn : n ∈ G) : q+δ ≤ r n ∧ r n ≤ q+1-δ := by
    obtain ⟨hj,hu⟩ := mem_filter.mp hn
    exact ⟨not_lt.mp (mem_filter.mp hj).2,not_lt.mp hu⟩
  have hconv : ∀ i ∈ G, ∀ j ∈ G, ∀ n, i ≤ n → n ≤ j → n ∈ G := by
    intro i hi j hj n hin hnj
    have hia := (mem_Icc.mp (mem_filter.mp (hG hi)).1).1
    have hjb := (mem_Icc.mp (mem_filter.mp (hG hj)).1).2
    have hn : n ∈ Icc a b := mem_Icc.mpr ⟨hia.trans hin,hnj.trans hjb⟩
    have hn' := located_interval ha hb hn
    have hu : r n ≤ q+1-δ :=
      (rate_anti hp (hI i (hG hi)) hn' hin).trans (hg i hi).2
    have hl : q+δ ≤ r n :=
      (hg j hj).1.trans (rate_anti hp hn' (hI j (hG hj)) hnj)
    have hfloor : ⌊r n⌋₊ = q := by
      apply le_antisymm
      · exact Nat.lt_succ_iff.mp ((Nat.floor_lt (by linarith [Nat.cast_nonneg (α:=ℝ) q] :
          0 ≤ r n)).mpr (by rw [Nat.cast_add_one]; linarith))
      · exact Nat.le_floor (by linarith)
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨hn,hfloor⟩,
      not_lt.mpr hl⟩,not_lt.mpr hu⟩
  have hgood := good_strip hp hs hs' G q (fun n hn ↦ hI n (hG hn)) hconv hg
  have he : (∑ n ∈ I, z n) =
      (∑ n ∈ L, z n) + ((∑ n ∈ U, z n) + ∑ n ∈ G, z n) := by
    rw [show (∑ n ∈ U, z n) + ∑ n ∈ G, z n = ∑ n ∈ J, z n from
      sum_filter_add_sum_filter_not J (fun n ↦ q+1-δ < r n) z]
    exact (sum_filter_add_sum_filter_not I (fun n ↦ r n < q+δ) z).symm
  change ‖∑ n ∈ I, z n‖ ≤ _
  rw [he]
  refine (norm_add_le _ _).trans ?_
  exact (add_le_add hl ((norm_add_le _ _).trans (add_le_add hu hgood))).trans_eq (by ring)

lemma dyadic_card (hp : 1 ≤ P) (ha : P ≤ (a:ℝ)) (hb : (b:ℝ) ≤ 2*P) :
    ((Icc a b).card:ℝ) ≤ P+1 := by
  apply card_span _ (zero_le_one.trans hp)
  intro i hi j hj _
  have hi' := (located_interval ha hb hi).lo
  have hj' := (located_interval ha hb hj).hi
  linarith

private lemma signal_scaled (hp : 1 ≤ P) (hs : 0 < s)
    (ha : P ≤ (a:ℝ)) (hb : (b:ℝ) ≤ 2*P) :
    ‖∑ n ∈ Icc a b, signal (s^2*P) n‖ ≤ 14*(s+P/s) := by
  have hp0 := zero_lt_one.trans_le hp
  by_cases hs' : s ≤ P
  · let D := range (⌊s^2/P⌋₊+1)
    have hD : ∀ n ∈ Icc a b, ⌊rate (s^2*P) n⌋₊ ∈ D := by
      intro n hn
      exact mem_range.mpr (Nat.lt_succ_of_le
        (Nat.floor_mono (rate_bound hp (located_interval ha hb hn))))
    rw [← sum_fiberwise_of_maps_to (g := fun n ↦ ⌊rate (s^2*P) n⌋₊) hD]
    calc
      _ ≤ ∑ _q ∈ D, 14*(P/s) := norm_sum_le_of_le D (fun q _ ↦ strip_sum hp hs hs' ha hb q)
      _ ≤ (s^2/P+1)*(14*(P/s)) := by
        unfold D
        rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_add_one]
        exact mul_le_mul_of_nonneg_right
          (add_le_add_left (Nat.floor_le (by positivity : 0 ≤ s^2/P)) _) (by positivity)
      _ = _ := by field_simp
  · exact (signal_trivial _ _).trans ((dyadic_card hp ha hb).trans
      (by linarith [div_pos hp0 hs]))

/-- A uniform estimate, slightly stronger than the coefficient 16 used in
the paper. The summation endpoints are integers in the closed real band. -/
theorem reciprocal_sum (hp : 1 ≤ P) (ha : P ≤ (a:ℝ)) (hb : (b:ℝ) ≤ 2*P)
    {A : ℝ} (hA : A ≠ 0) :
    ‖∑ n ∈ Icc a b, wave (A/n)‖ ≤
      14*(Real.sqrt (|A|/P)+P/Real.sqrt (|A|/P)) := by
  have hp0 := zero_lt_one.trans_le hp
  have hA0 := abs_pos.mpr hA
  have hs := Real.sqrt_pos.mpr (div_pos hA0 hp0)
  have h := signal_scaled hp hs ha hb
  rw [Real.sq_sqrt (div_pos hA0 hp0).le,div_mul_cancel₀ _ hp0.ne'] at h
  rcases lt_or_gt_of_ne hA with hn|hn
  · rw [abs_of_neg hn] at h ⊢
    simpa only [signal,neg_div,wave_neg,← map_sum,RCLike.norm_conj] using h
  · rw [abs_of_pos hn] at h ⊢
    exact h

end Ptwo.Bil
