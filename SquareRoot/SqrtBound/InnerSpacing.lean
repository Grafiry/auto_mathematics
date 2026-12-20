import SqrtBound.Ratios

/-! Discrete spacings of the square-root differences. No differentiation,
asymptotic spacing hypothesis, or sampling assumption is used. -/
noncomputable section
open Finset
namespace RootSieve
def overlap (I : Finset ℕ) (q : ℕ) := I.filter fun k => k+q ∈ I
def rootSum (q k : ℕ) : ℝ := Real.sqrt ↑(k+q) + Real.sqrt ↑k

namespace Frame
variable (s : Frame) {q k j : ℕ} {I : Finset ℕ}

def g (q k : ℕ) : ℝ := Real.sqrt s.K / rootSum q k

lemma overlap_le (hi : I ⊆ Icc s.K (4*s.K)) :
    overlap I q ⊆ Icc s.K (4*s.K) := (filter_subset _ _).trans hi

lemma rootRange (hi : I ⊆ Icc s.K (4*s.K)) (hk : k ∈ overlap I q) :
    Real.sqrt s.K ≤ Real.sqrt k ∧ Real.sqrt k ≤ 2*Real.sqrt s.K ∧
    Real.sqrt s.K ≤ rootSum q k ∧ rootSum q k ≤ 4*Real.sqrt s.K := by
  obtain ⟨hk₁,hk₂⟩ := mem_filter.mp hk
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp (hi hk₁)
  have h₃ := (mem_Icc.mp (hi hk₂)).2
  have ha : Real.sqrt s.K ≤ Real.sqrt k := Real.sqrt_le_sqrt (by exact_mod_cast h₁)
  have hb : Real.sqrt k ≤ 2*Real.sqrt s.K := by
    rw [Real.sqrt_le_iff, mul_pow, Real.sq_sqrt (by positivity)]
    norm_num
    exact_mod_cast h₂
  have hc : Real.sqrt ↑(k+q) ≤ 2*Real.sqrt s.K := by
    rw [Real.sqrt_le_iff, mul_pow, Real.sq_sqrt (by positivity)]
    norm_num
    exact_mod_cast h₃
  unfold rootSum
  exact ⟨ha,hb,ha.trans (le_add_of_nonneg_left (by positivity)),by linarith only [hb,hc]⟩

lemma g_le (hi : I ⊆ Icc s.K (4*s.K)) (hk : k ∈ overlap I q) :
    |s.g q k| ≤ 32 := by
  have ha := (s.rootRange hi hk).2.2.1
  have hK := Real.sqrt_pos_of_pos s.Kpos
  have hr := hK.trans_le ha
  rw [g, abs_of_pos (by positivity)]
  exact (div_le_one_of_le₀ ha hr.le).trans (by norm_num)

private lemma sr_diff (q k j : ℕ) :
    |Real.sqrt (k:ℝ)-Real.sqrt j| ≤ |rootSum q k - rootSum q j| := by
  have aux (a b : ℕ) (h : a ≤ b) :
      Real.sqrt (b:ℝ) - Real.sqrt a ≤ rootSum q b - rootSum q a := by
    have ht : Real.sqrt ↑(a+q) ≤ Real.sqrt ↑(b+q) :=
      Real.sqrt_le_sqrt (by exact_mod_cast Nat.add_le_add_right h q)
    unfold rootSum
    linarith only [ht]
  rcases le_total j k with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.sqrt_le_sqrt (by exact_mod_cast h)))]
    exact (aux j k h).trans (le_abs_self _)
  · rw [abs_sub_comm, abs_sub_comm (rootSum _ _),
      abs_of_nonneg (sub_nonneg.mpr (Real.sqrt_le_sqrt (by exact_mod_cast h)))]
    exact (aux k j h).trans (le_abs_self _)

lemma spacing (hi : I ⊆ Icc s.K (4*s.K)) (hk : k ∈ overlap I q)
    (hj : j ∈ overlap I q) {X : ℝ} (hX : 0 < X) (h : |s.g q k - s.g q j| ≤ 1/X) :
    |(k:ℝ) - j| ≤ 64*s.K/X := by
  obtain ⟨_,hk',hk₁,hk₂⟩ := s.rootRange hi hk
  obtain ⟨_,hj',hj₁,hj₂⟩ := s.rootRange hi hj
  have hK := Real.sqrt_pos_of_pos s.Kpos
  have hkr := hK.trans_le hk₁
  have hjr := hK.trans_le hj₁
  have hid : rootSum q k - rootSum q j =
      (s.g q j - s.g q k) * rootSum q k * rootSum q j / Real.sqrt s.K := by
    unfold g
    field_simp
  have hp : |Real.sqrt (k:ℝ)-Real.sqrt j| ≤ 16*Real.sqrt s.K/X := by
    apply (sr_diff q k j).trans
    rw [hid,abs_div,abs_mul,abs_mul,abs_of_pos hK,abs_of_pos hkr,abs_of_pos hjr,abs_sub_comm]
    calc
      _ ≤ 1/X * (4*Real.sqrt s.K) * (4*Real.sqrt s.K) / Real.sqrt s.K := by gcongr
      _ = _ := by field_simp; ring
  have hsq : (k:ℝ)-j = (Real.sqrt k+Real.sqrt j)*(Real.sqrt k-Real.sqrt j) := by
    rw [← sq_sub_sq, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  rw [hsq,abs_mul,abs_of_nonneg (by positivity : 0 ≤ Real.sqrt (k:ℝ)+Real.sqrt j)]
  calc
    _ ≤ (4*Real.sqrt s.K)*(16*Real.sqrt s.K/X) := by
      gcongr
      linarith only [hk',hj']
    _ = _ := by
      rw [← mul_div_assoc, show 4*Real.sqrt s.K*(16*Real.sqrt s.K) =
        64 * (Real.sqrt s.K)^2 by ring,Real.sq_sqrt (by positivity)]

lemma close_inner (hi : I ⊆ Icc s.K (4*s.K)) (q : ℕ) {X : ℝ} (hX : 0 < X) :
    ((near (overlap I q) (s.g q) X).card:ℝ) ≤ 512*s.K*(1+s.K/X) := by
  let J := overlap I q ×ˢ offsets (64*s.K/X)
  have hsub : (near (overlap I q) (s.g q) X).card ≤ J.card := by
    apply card_le_card_of_injOn (fun z => (z.1,(z.1:ℤ)-z.2))
    · intro z hz
      obtain ⟨hz,h⟩ := mem_filter.mp hz
      obtain ⟨hk,hj⟩ := mem_product.mp hz
      apply mem_product.mpr
      refine ⟨hk,mem_offsets ?_⟩
      push_cast
      exact s.spacing hi hk hj hX h
    · rintro ⟨k,j⟩ _ ⟨k',j'⟩ _ he
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl,h⟩ := he
      have : j = j' := by omega
      rw [this]
  apply (Nat.cast_le.mpr hsub).trans
  rw [show J = _ from rfl,card_product,Nat.cast_mul]
  calc
    _ ≤ (4*(s.K:ℝ))*(2*(64*s.K/X)+1) :=
      mul_le_mul (card_I_le s.K1 (s.overlap_le hi)) (card_offsets (by positivity))
        (by positivity) (by positivity)
    _ ≤ _ := by field_simp; nlinarith [s.Kpos]
end Frame
end RootSieve
