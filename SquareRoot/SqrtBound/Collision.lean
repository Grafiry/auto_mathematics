import SqrtBound.Ratios

/-! Fix the first triple, the second numerator and an integer determinant.
The remaining four positive factors have prescribed product, including at
determinant zero. All four are divisors of the same small positive integer. -/
noncomputable section
open Finset Classical
namespace RootSieve.Frame

variable (s : Frame) {A : Finset Triple} {Y X : ℝ}

private def bucket (z : Label × Label) : Triple × ℕ × ℤ :=
  (z.1.1, z.2.2, determinant z.1 z.2)

private lemma fixed_product {z z' : Label × Label} (h : bucket z = bucket z') :
    z.1.2 * den z.2.1 = z'.1.2 * den z'.2.1 := by
  obtain ⟨ht,ht'⟩ := Prod.mk.inj h
  obtain ⟨hl,he⟩ := Prod.mk.inj ht'
  unfold determinant at he
  rw [ht,hl] at he
  exact_mod_cast sub_left_inj.mp he

private lemma four_factors {n : ℕ} (hn : n ≠ 0) {z : Label × Label}
    (he : z.1.2 * den z.2.1 = n) :
    (z.1.2,z.2.1) ∈ n.divisors ×ˢ (n.divisors ×ˢ (n.divisors ×ˢ n.divisors)) := by
  have hd : den z.2.1 ∣ n := he ▸ dvd_mul_left _ _
  have hm : z.2.1.1 * z.2.1.2.1 ∣ n := (dvd_mul_right _ _).trans hd
  exact mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨he ▸ dvd_mul_right _ _, hn⟩,
    mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨(dvd_mul_right _ _).trans hm,hn⟩,
      mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨(dvd_mul_left _ _).trans hm,hn⟩,
        Nat.mem_divisors.mpr ⟨(dvd_mul_left _ _).trans hd,hn⟩⟩⟩⟩

private lemma bucket_count (hT : 4 ≤ s.T) (hd : DivBudget s.T Y) (hA : s.Good A)
    (X : ℝ) (w : Triple × ℕ × ℤ) :
    (((near (A ×ˢ dual s.L) s.y X).filter (fun z => bucket z = w)).card : ℝ) ≤ Y^4 := by
  let S := (near (A ×ˢ dual s.L) s.y X).filter (fun z => bucket z = w)
  rcases S.eq_empty_or_nonempty with hs|⟨z,hz⟩
  · change (S.card : ℝ) ≤ _
    rw [hs,card_empty,Nat.cast_zero]
    positivity
  obtain ⟨hz,hz'⟩ := mem_filter.mp hz
  obtain ⟨h₁,h₂⟩ := mem_product.mp (mem_filter.mp hz).1
  have hl := (mem_product.mp h₁).2
  have hv := hA _ (mem_product.mp h₂).1
  let n := z.1.2 * den z.2.1
  have hn : n ≠ 0 := (Nat.mul_pos (mem_dual hl).1 (s.pos_triple hv).2.2.2).ne'
  have hc := hd n hn (s.product_bound (i := z.1) (j := z.2) hT hl hv)
  have hb : S.card ≤ (n.divisors ×ˢ (n.divisors ×ˢ (n.divisors ×ˢ n.divisors))).card := by
    apply card_le_card_of_injOn (fun v => (v.1.2,v.2.1))
    · intro v hv
      exact four_factors hn (fixed_product ((mem_filter.mp hv).2.trans hz'.symm))
    · intro v hv t ht heq
      obtain ⟨hd,hl'⟩ := Prod.mk.inj ((mem_filter.mp hv).2.trans (mem_filter.mp ht).2.symm)
      obtain ⟨h₃,h₄⟩ := Prod.mk.inj heq
      exact Prod.ext (Prod.ext hd h₃) (Prod.ext h₄ (Prod.mk.inj hl').1)
  apply (Nat.cast_le.mpr hb).trans
  simp only [card_product,Nat.cast_mul]
  rw [show (n.divisors.card:ℝ) * (n.divisors.card * (n.divisors.card *
      (n.divisors.card:ℝ))) = (n.divisors.card:ℝ)^4 by ring]
  exact pow_le_pow_left₀ (by positivity) hc 4

theorem close_labels (hT : 4 ≤ s.T) (hd : DivBudget s.T Y) (hA : s.Good A)
    (hX : 0 < X) :
    ((near (A ×ˢ dual s.L) s.y X).card : ℝ) ≤
      A.card * (128*s.L * (2*(1024*s.C*s.L/X)+1)) * Y^4 := by
  let J := A ×ˢ (dual s.L ×ˢ offsets (1024*s.C*s.L/X))
  have hS : ∀ z ∈ near (A ×ˢ dual s.L) s.y X, ∃ w ∈ J, bucket z = w := by
    intro z hz
    obtain ⟨hz,h⟩ := mem_filter.mp hz
    obtain ⟨hi,hj⟩ := mem_product.mp hz
    exact ⟨bucket z,mem_product.mpr ⟨(mem_product.mp hi).1,
      mem_product.mpr ⟨(mem_product.mp hj).2,mem_offsets (s.det_bound hA hX hi hj h)⟩⟩,rfl⟩
  apply (card_cover _ J (fun w z => bucket z = w) hS
    (fun w _ => s.bucket_count hT hd hA X w)).trans
  simp only [J,card_product,Nat.cast_mul]
  have := s.Lpos
  have := s.Cpos
  gcongr
  · exact dual_card s.Lpos.le
  · exact card_offsets (by positivity)

theorem close_eligible (hT : 4 ≤ s.T) (hd : DivBudget s.T Y) (hA : s.Good A)
    (hX : 0 < X) (hY : 1 ≤ Y) {q : ℕ} (hq : 1 ≤ q) (hq' : (q:ℝ) ≤ s.T) :
    ((near (s.eligibleSet A q ×ˢ dual s.L) s.y X).card : ℝ) ≤
      2^23 * Y^5 * s.ρ * (s.C*s.L) * (1+s.C*s.L/X) := by
  have he : s.Good (s.eligibleSet A q) := fun _ hu => hA _ (mem_filter.mp hu).1
  have hc := s.count_eligible hA hT hq hq' hY hd
  apply (s.close_labels hT hd he hX).trans
  have hC := s.Cpos
  have hL := s.Lpos
  have hr := s.ρpos
  have hy := zero_lt_one.trans_le hY
  have h₂ : 2*(1024*s.C*s.L/X)+1 ≤ 2048*(1+s.C*s.L/X) := by
    field_simp
    linarith
  calc
    _ ≤ 32*s.ρ*s.C*Y * (128*s.L*(2048*(1+s.C*s.L/X))) * Y^4 := by gcongr
    _ = _ := by ring
end RootSieve.Frame
