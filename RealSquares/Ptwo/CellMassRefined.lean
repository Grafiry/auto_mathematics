import Ptwo.CellMassSharp

/-! Simultaneous refined upper bounds for every odd-prime marginal. -/

noncomputable section
open Finset
namespace Ptwo.CellMass

def Refined (j : ℝ → ℝ) (P : Finset ℕ) (a R : ℝ) (S : Finset ℕ) (f : ℕ → ℝ → ℝ) :=
  ∀ q ∈ P, 3 ≤ q → ∀ r ≤ R, marg S f q r ≤ F j a (r-T q) +
    (F j a (r-T q) - F j a (r-T q-right q))/((q:ℝ)-1) ∧ marg S f q r ≤ F j a r

structure RefinedEnclosure (j : ℝ → ℝ) (y r c β R : ℝ) (S : Finset ℕ) (g : ℕ → ℝ) : Prop
    extends Enclosure j y r c β R S g where
  le_G : ∀ q : ℕ, q.Prime → 3 ≤ q → (q:ℝ) < y → Gram.J S g q ≤ Gram.G S g
  refined : ∀ q : ℕ, q.Prime → 3 ≤ q → (q:ℝ) < y →
    Gram.J S g q ≤ β * (F j (T y) (r-T q) +
      (F j (T y) (r-T q) - F j (T y) (r-T q-right q))/((q:ℝ)-1))

variable {j : ℝ → ℝ} {a c κ β R r y : ℝ} {p n : ℕ} {S : Finset ℕ} {f : ℕ → ℝ → ℝ}

theorem gain_total_le (hj : Profile j) (hp : p.Prime) (r : ℝ) :
    p * (F j (right p) r - F j (T p) r) ≤ F j (right p) r := by
  rcases le_total r 0 with hr|hr
  · rw [F_zero hj (right_pos hp) hr,F_zero hj (T_pos _) hr]
    simp
  have hp' := prime_gt hp
  have ht := T_pos p
  have h₁ := hj.mono (div_le_div_of_nonneg_left hr ht (right_gt hp).le)
  have h₂ : ((p:ℝ)-1) * F j (right p) r ≤ p * F j (T p) r := by
    rw [F,F,← mul_assoc,← mul_assoc,show ((p:ℝ)-1) * right p = p * T p by
      have := sub_pos.mpr hp'
      rw [right,factor]
      field_simp]
    exact mul_le_mul_of_nonneg_left h₁ (by positivity)
  linarith only [h₂]

theorem refined_step (hj : Profile j) (h : State j (below p) (T p) R S f)
    (he : Refined j (below p) (T p) R S f) (hp : p.Prime) (hn : R ≤ n*T p) :
    Refined j (insert p (below p)) (right p) R (adjoin p S) (update n p f) := by
  intro q hq h₃ t ht
  rcases mem_insert.mp hq with hq|hq
  · subst q
    have he' := marg_new hp.pos (prime_fresh h hp) h.cont 1 n t
    rw [Nat.mul_one,new_mass hj h hp hn ht] at he'
    rw [he']
    exact ⟨cell_refined hj hp t,gain_total_le hj hp t⟩
  · rw [marg_old hp.pos (prime_fresh h hp) h.cont (earlier_coprime hp hq)]
    constructor
    · exact transfer_refined hj (mem_below.mp hq).2 (T_pos _) (right_gt hp).le
        (marg_cont h.cont _) (ht.trans hn) (fun u hu => (he q hq h₃ u (hu.trans ht)).1)
    · have hlo : ∀ u ≤ t, marg S f q u ≤ 1 * F j (T p) (u-0) := by
        intro u hu
        rw [one_mul,sub_zero]
        exact (he q hq h₃ u (hu.trans ht)).2
      simpa only [one_mul,sub_zero] using transfer_hi hj (T_pos p) (right_gt hp).le
        (marg_cont h.cont q) (ht.trans hn) le_rfl hlo

private theorem refined_nat (hj : Profile j) (hlog : ShiftOK) (R : ℝ) {N : ℕ} (hN : 3 ≤ N) :
    ∃ S f, State j (below N) (T N) R S f ∧ Refined j (below N) (T N) R S f := by
  induction N, hN using Nat.le_induction with
  | base =>
    refine ⟨{1},fun _ => F j (T 3),by simpa using base_state hj R,?_⟩
    intro q hq h
    norm_num [below_three] at hq
    omega
  | succ p hp₃ ih =>
    obtain ⟨S,f,h,he⟩ := ih
    have hset : below ((p+1:ℕ):ℝ) = if p.Prime then insert p (below p) else below p := by
      rw [below, Nat.ceil_natCast, Nat.primesBelow_succ, below, Nat.ceil_natCast]
    by_cases hp : p.Prime
    · rw [hset, ite_eq_left hp, Nat.cast_add, Nat.cast_one, next_cell hp]
      obtain ⟨n,hn⟩ := exists_nat_gt (R/T p)
      have hr := ((div_lt_iff₀ (T_pos _)).mp hn).le
      exact ⟨_,_,state_step hj h hp hp₃ (hlog _ hp hp₃) hr,refined_step hj h he hp hr⟩
    · rw [ite_eq_right hp] at hset
      have ht : T ((p+1 : ℕ):ℝ) = T p := by rw [T, T, hset]
      rw [hset,ht]
      exact ⟨S,f,h,he⟩

theorem measure_refined_of_shift (hj : Profile j) (hlog : ShiftOK) (hy : 3 ≤ y) (hr : 0 < r)
    (hc : 0 ≤ c) (hb : 0 < β) (hR : 1 ≤ R) (hscale : lam*r + κ ≤ Real.log R)
    (hs : Capacity j c κ β) :
    ∃ S g, RefinedEnclosure j y r c β R S g := by
  have hN : 3 ≤ ⌈y⌉₊ := by exact_mod_cast hy.trans (Nat.le_ceil y)
  have he : below (⌈y⌉₊:ℝ) = below y := by rw [below, Nat.ceil_natCast]; rfl
  have ht : T (⌈y⌉₊:ℝ) = T y := by rw [T, T, he]
  obtain ⟨S,f,h,he'⟩ := refined_nat hj hlog r hN
  rw [he,ht] at h he'
  have he₀ := enclosure_of_state hj hy hr hc hb hR hscale hs h
  refine ⟨_,_,he₀,?_,?_⟩
  · intro q hp h₃ hlt
    rw [he₀.mass]
    exact (pack_marg h hc hb R (odd_coprime hp h₃)).trans_le (mul_le_mul_of_nonneg_left
      (he' q (mem_below.mpr ⟨hlt,hp⟩) h₃ r le_rfl).2 hb.le)
  · intro q hp h₃ hlt
    exact (pack_marg h hc hb R (odd_coprime hp h₃)).trans_le (mul_le_mul_of_nonneg_left
      (he' q (mem_below.mpr ⟨hlt,hp⟩) h₃ r le_rfl).1 hb.le)

theorem measure_refined (hj : Profile j) (hr : Rosser23) (ha : AxlerProduct)
    (hy : 3 ≤ y) (hL : 0 < r) (hc : 0 ≤ c) (hβ : 0 < β) (_hκ : 0 ≤ κ)
    (hR : 1 ≤ R) (hscale : lam*r+κ ≤ Real.log R) (hs : Capacity j c κ β) :
    ∃ S g, RefinedEnclosure j y r c β R S g :=
  measure_refined_of_shift hj (shift_ok hr ha) hy hL hc hβ hR hscale hs

theorem RefinedEnclosure.absolute {g : ℕ → ℝ}
    (h : RefinedEnclosure j y r c β R S g) (hj : Profile j) (hb : 0 < β)
    (q : ℕ) (hp : q.Prime) (h₃ : 3 ≤ q) (hlt : (q:ℝ) < y) :
    Gram.J S g q ≤ β * (F j (T y) (r-T q) + right q/((q:ℝ)-1)) := by
  refine (h.refined q hp h₃ hlt).trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) hb.le)
  apply div_le_div_of_nonneg_right _ (sub_nonneg.mpr (prime_gt hp).le)
  have hle := F_lipschitz hj (T_pos y) (sub_le_self (r-T q) (right_pos hp).le)
  rwa [sub_sub_cancel] at hle

end Ptwo.CellMass
