import Ptwo.SmallMarksJump

/-! Squarefree products of the earlier primes and their total moment. -/

noncomputable section
open Real Finset
namespace Ptwo.SmallMarks

variable {p : ℕ} {A : Finset ℕ}

private theorem moment_three (t : ℝ) :
    moment {1,2} t = 1 + exp (t*log 2) := by
  simp [moment,Nat.totient_two]

theorem products_three : Products 3 {1,2} := by
  constructor
  · simp
  · intro d hd
    simp only [mem_insert, mem_singleton] at hd
    rcases hd with rfl|rfl
    · exact squarefree_one
    · exact Nat.prime_two.prime.squarefree
  · intro d hd q hq
    simp only [mem_insert, mem_singleton] at hd
    rcases hd with rfl|rfl
    · simp at hq
    · rw [Nat.prime_two.primeFactors, mem_singleton] at hq
      omega
  · norm_num [moment_three,CellMass.T_three]
  · intro U hu
    rw [moment_three]
    norm_num only [Nat.cast_ofNat]
    norm_num only [Nat.cast_ofNat] at hu
    have hU := (T_pos 3).trans_le hu
    have h₁ := one_le_exp (mul_nonneg (texp_pos hU).le (log_nonneg (by norm_num : (1:ℝ) ≤ 2)))
    have h₂ : exp (texp U * log 2) ≤ exp (texp U * log 2 + 6.4*T 3/U) :=
      exp_le_exp.mpr (le_add_of_nonneg_right (by have := T_pos 3; positivity))
    rw [CellMass.T_three]
    linarith only [h₁,h₂]

theorem products_step (hp : p.Prime) (hlog : log p ≤ lam*T p) (h : Products p A) :
    Products (p+1) (CellMass.adjoin p A) := by
  have hs : CellMass.Fresh A p := by
    intro d hd he
    exact (lt_irrefl p) (h.earlier d hd p (Nat.mem_primeFactors.mpr ⟨hp,he,(h.sf d hd).ne_zero⟩))
  have hnext : T ((p+1:ℕ):ℝ) = right p := by
    rw [Nat.cast_add,Nat.cast_one,next_cell hp]
  refine ⟨mem_union_left _ h.one,?_,?_,?_,?_⟩
  · intro d hd
    rcases mem_union.mp hd with hd|hd
    · exact h.sf d hd
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hd
    exact (Nat.squarefree_mul (hp.coprime_iff_not_dvd.mpr (hs k hk))).mpr
      ⟨hp.prime.squarefree,h.sf k hk⟩
  · intro d hd q hq
    rcases mem_union.mp hd with hd|hd
    · exact Nat.lt_succ_of_lt (h.earlier d hd q hq)
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hd
    rw [Nat.primeFactors_mul hp.ne_zero (h.sf k hk).ne_zero, hp.primeFactors,
      mem_union,mem_singleton] at hq
    rcases hq with he|he
    · omega
    · exact Nat.lt_succ_of_lt (h.earlier k hk q he)
  · rw [moment_add hp h, h.mass, zero_mul, exp_zero, hnext, right, ← mul_assoc]
    have hd := sub_pos.mpr (prime_gt hp)
    rw [factor]
    field_simp
    ring
  · intro U hu
    rw [hnext] at hu ⊢
    have ht := T_pos p
    have hU := (right_gt hp).le.trans hu
    have hd := sub_pos.mpr (prime_gt hp)
    have hg := eg_pos
    rw [moment_add hp h]
    refine (mul_le_mul (h.upper U hU) (jump_le hp hlog hU) (by positivity) (by positivity)).trans_eq ?_
    rw [mul_mul_mul_comm, ← exp_add, show texp U * log 2 + 6.4*T p/U +
      6.4*(right p-T p)/U = texp U * log 2 + 6.4*right p/U by ring, mul_assoc eg]
    rfl

theorem products_exist (hlog : CellMass.ShiftOK) (hp : 3 ≤ p) : ∃ A, Products p A := by
  induction p,hp using Nat.le_induction with
  | base => exact ⟨_,products_three⟩
  | succ p hp ih =>
    obtain ⟨A,h⟩ := ih
    by_cases hpr : p.Prime
    · exact ⟨_,products_step hpr (hlog _ hpr hp) h⟩
    · have he : below ((p+1:ℕ):ℝ) = below p := by
        rw [below,Nat.ceil_natCast,Nat.primesBelow_succ,ite_eq_right hpr,below,Nat.ceil_natCast]
      have ht : T ((p+1:ℕ):ℝ) = T p := by rw [T,T,he]
      refine ⟨A,h.one,h.sf,fun d hd q hq => Nat.lt_succ_of_lt (h.earlier d hd q hq),?_,?_⟩
      · rw [ht,h.mass]
      · rw [ht]
        exact h.upper

theorem moment_at (h : Products p A) :
    moment A (texp (T p)) ≤ eg*T p * exp (texp (T p) * log 2 + 6.4) := by
  have ht := T_pos p
  simpa only [mul_div_cancel_right₀ _ ht.ne'] using h.upper (T p) le_rfl

end Ptwo.SmallMarks
