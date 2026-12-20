import Ptwo.GramForm

/-!
# Entrywise bounds without division by J

For a multiplier a put x_q = J_q a_q. Comparison of the linear,
diagonal and off-diagonal terms produces a quadratic form in x.
No positivity assumption on J_q, beyond nonnegativity, is used.
-/

noncomputable section
open Finset
namespace Ptwo.Gram

structure Envelope (S Q : Finset ℕ) (g : ℕ → ℝ) (A : ℝ)
    (t D : ℕ → ℝ) (C : ℕ → ℕ → ℝ) : Prop where
  drift : ∀ q ∈ Q, delta S g A q ≤ J S g q * D q
  diagonal : ∀ q ∈ Q, J S g q ^ 2 / G S g - q * J S g q ≤
    J S g q ^ 2 * (C q q - 1 / t q)
  mixed : ∀ q ∈ Q, ∀ v ∈ Q, q ≠ v →
    J S g q * J S g v / G S g - Hpair S g q v ≤ J S g q * J S g v * C q v

def centered (S : Finset ℕ) (g : ℕ → ℝ) (q v : ℕ) :=
  J S g q * J S g v/G S g - entry S g q v

def adjusted (t : ℕ → ℝ) (C : ℕ → ℕ → ℝ) (q v : ℕ) :=
  C q v - if q = v then 1 / t q else 0

variable {S Q : Finset ℕ} {g t D u a : ℕ → ℝ} {A B : ℝ} {C : ℕ → ℕ → ℝ}

theorem dual_bil (h : Data S Q g) (A : ℝ) (a : ℕ → ℝ) :
    dual S Q g A a = 2 * linear S Q g A a + bil Q (centered S g) a a := by
  rw [dual_eq h, functional, quad_matrix h, sub_eq_add_neg]
  congr 1
  unfold bil
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun q _ => ?_
  rw [← sum_neg_distrib]
  exact sum_congr rfl fun v _ => by unfold centered; ring

theorem form_bil (Q : Finset ℕ) (t D : ℕ → ℝ) (C : ℕ → ℕ → ℝ) (x : ℕ → ℝ) :
    form Q t D C x = 2 * dot Q D x + bil Q (adjusted t C) x x := by
  have he : bil Q (adjusted t C) x x = bil Q C x x - diag Q t x := by
    unfold bil diag adjusted
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun q hq => ?_
    simp only [sub_mul, sum_sub_distrib, ite_mul, zero_mul, sum_ite_eq, ite_eq_left hq]
    ring
  rw [form, he]
  ring

theorem centered_le (h : Data S Q g) (he : Envelope S Q g A t D C)
    {q v : ℕ} (hq : q ∈ Q) (hv : v ∈ Q) :
    centered S g q v ≤ J S g q * J S g v * adjusted t C q v := by
  unfold centered adjusted
  by_cases hqv : q = v
  · subst v
    rw [entry_diag, ite_eq_left rfl, ← sq]
    exact he.diagonal q hq
  · rw [entry_off _ _ (h.prime q hq) (h.prime v hv) hqv, ite_eq_right hqv, sub_zero]
    exact he.mixed q hq v hv hqv

theorem dual_le_form (h : Data S Q g) (he : Envelope S Q g A t D C) (ha : Positive Q a) :
    dual S Q g A a ≤ form Q t D C (scaled (J S g) a) := by
  rw [dual_bil h, form_bil]
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ (by norm_num)) ?_
  · refine sum_le_sum fun q hq => ?_
    exact (mul_le_mul_of_nonneg_right (he.drift q hq) (ha q hq)).trans_eq
      (by unfold scaled; ring)
  · refine sum_le_sum fun q hq => sum_le_sum fun v hv => ?_
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (centered_le h he hq hv) (ha q hq)) (ha v hv)).trans_eq (by unfold scaled; ring)

theorem of_form_bound (h : Data S Q g) (hA : 0 ≤ A) (he : Envelope S Q g A t D C)
    (hb : ∀ x, Positive Q x → form Q t D C x ≤ B) :
    ∃ y, Feasible S Q A y ∧ obj S g y ≤ A^2/G S g + B := by
  apply construct h hA
  intro a ha
  exact add_le_add le_rfl ((dual_le_form h he ha).trans
    (hb _ (fun q hq => mul_nonneg (J_nonneg h q) (ha q hq))))

theorem direct_super (h : Data S Q g) (hA : 0 ≤ A) (he : Envelope S Q g A t D C)
    (hc : MatrixOK Q C) (hd : Positive Q D) (hu : ∀ i ∈ Q, 0 < u i)
    (hs : ∀ i ∈ Q, D i + applyC Q C u i ≤ u i/t i) :
    ∃ y, Feasible S Q A y ∧ obj S g y ≤ A^2/G S g + dot Q D u :=
  of_form_bound h hA he (fun x _ => super_bound hc hd hu hs x)

end Ptwo.Gram
