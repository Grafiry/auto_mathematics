import SqrtBound.FrameBounds
import SqrtBound.Divisors

noncomputable section
open Finset
namespace RootSieve

lemma card_cover {α β : Type} [DecidableEq α] (A : Finset α) (J : Finset β)
    (P : β → α → Prop) [∀ i, DecidablePred (P i)]
    (hs : ∀ a ∈ A, ∃ i ∈ J, P i a) {Y : ℝ}
    (hb : ∀ i ∈ J, ((A.filter (P i)).card : ℝ) ≤ Y) :
    (A.card:ℝ) ≤ J.card * Y := by
  have hin : A ⊆ J.biUnion (fun i => A.filter (P i)) := by
    intro a ha
    obtain ⟨i,hi,h⟩ := hs a ha
    exact mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨ha,h⟩⟩
  refine (Nat.cast_le.mpr ((card_le_card hin).trans card_biUnion_le)).trans ?_
  rw [Nat.cast_sum]
  simpa using sum_le_sum hb

lemma upto_mem {R : ℝ} {n : ℕ} (hn : 1 ≤ n) (h : (n:ℝ) ≤ R) : n ∈ upto R :=
  mem_Icc.mpr ⟨hn, Nat.le_floor h⟩
lemma upto_card {R : ℝ} (h : 0 ≤ R) : ((upto R).card : ℝ) ≤ R := by
  simp only [upto, Nat.card_Icc, Nat.add_sub_cancel]
  exact Nat.floor_le h
lemma mem_dual {L : ℝ} {l : ℕ} (hl : l ∈ dual L) :
    1 ≤ l ∧ L/128 ≤ l ∧ (l:ℝ) ≤ 128*L := by
  obtain ⟨hl,h₀⟩ := mem_filter.mp hl
  obtain ⟨hl,h₁⟩ := mem_Icc.mp hl
  have h₂ : (1:ℕ) ≤ ⌊128*L⌋₊ := hl.trans h₁
  have h₃ := (Nat.one_le_floor_iff _).mp h₂
  exact ⟨hl,h₀,(Nat.cast_le.mpr h₁).trans (Nat.floor_le (zero_le_one.trans h₃))⟩
lemma dual_card {L : ℝ} (hL : 0 ≤ L) : ((dual L).card:ℝ) ≤ 128*L :=
  (Nat.cast_le.mpr (card_filter_le _ _)).trans (upto_card (by positivity))
lemma card_I_le {K : ℕ} {I : Finset ℕ} (hK : 1 ≤ K) (hi : I ⊆ Icc K (4*K)) :
    (I.card:ℝ) ≤ 4*K := by
  have hc := card_le_card hi
  rw [Nat.card_Icc] at hc
  exact_mod_cast (show I.card ≤ 4*K by omega)
lemma card_signed (n : ℕ) :
    ((Icc (-(n:ℤ)) (n:ℤ)).card:ℝ) = 2*n + 1 := by
  have hc : (Icc (-(n:ℤ)) (n:ℤ)).card = 2*n+1 := by rw [Int.card_Icc]; omega
  exact_mod_cast hc

namespace Frame
variable (s : Frame)
def Good (A : Finset Triple) : Prop := ∀ u ∈ A, valid s.N s.D u

lemma valid_box {u : Triple} (h : valid s.N s.D u) :
    u ∈ upto (4*s.D) ×ˢ (upto (2*s.R) ×ˢ upto (2*s.R)) := by
  have hp := s.pos_triple h
  exact mem_product.mpr ⟨upto_mem hp.1 (by exact_mod_cast h.2.1.le),
    mem_product.mpr ⟨upto_mem hp.2.1 (s.r_range h).2, upto_mem hp.2.2.1 (s.s_range h).2⟩⟩

theorem card_triples {A : Finset Triple} (hA : s.Good A) : (A.card:ℝ) ≤ 16*s.C := by
  have hR := s.Rpos
  have hc := card_le_card (show A ⊆ _ from fun u hu => s.valid_box (hA u hu))
  apply (Nat.cast_le.mpr hc).trans
  simp only [card_product, Nat.cast_mul]
  calc
    _ ≤ (4*(s.D:ℝ))*((2*s.R)*(2*s.R)) := by
      gcongr <;> apply upto_card <;> positivity
    _ = _ := by rw [s.C_DR]; ring
end Frame
end RootSieve
