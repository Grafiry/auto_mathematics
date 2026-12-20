import Ptwo.GramForm

/-!
# Distributing variables between bins

push sends a vector through a finite matrix of split weights. pull
moves the test vector in the reverse direction. The two identities
for dot products and bilinear forms hold for arbitrary real weights.
-/

noncomputable section
open Finset
namespace Ptwo.Gram

def push (Q : Finset ℕ) (w : ℕ → ℕ → ℝ) (x : ℕ → ℝ) (i : ℕ) :=
  ∑ q ∈ Q, w q i * x q

def pull (I : Finset ℕ) (w : ℕ → ℕ → ℝ) (D : ℕ → ℝ) (q : ℕ) :=
  ∑ i ∈ I, w q i * D i

def mix (I : Finset ℕ) (w C : ℕ → ℕ → ℝ) (q v : ℕ) :=
  ∑ i ∈ I, w q i * pull I w (C i) v

def allowance (I : Finset ℕ) (w r : ℕ → ℕ → ℝ) (q : ℕ) :=
  (∑ i ∈ I, w q i / r q i)⁻¹

structure Split (Q I : Finset ℕ) (w : ℕ → ℕ → ℝ) : Prop where
  nonneg : ∀ q ∈ Q, ∀ i ∈ I, 0 ≤ w q i
  unit : ∀ q ∈ Q, (∑ i ∈ I, w q i) = 1

structure Capacity (Q I : Finset ℕ) (w r : ℕ → ℕ → ℝ) (t : ℕ → ℝ) : Prop where
  positive : ∀ q ∈ Q, ∀ i ∈ I, 0 < w q i → 0 < r q i
  cost : ∀ i ∈ I, (∑ q ∈ Q, w q i * r q i) ≤ t i
  tpos : ∀ i ∈ I, 0 < t i

variable {Q I : Finset ℕ} {w r : ℕ → ℕ → ℝ} {t : ℕ → ℝ}

theorem dot_push (Q I : Finset ℕ) (w : ℕ → ℕ → ℝ) (x D : ℕ → ℝ) :
    dot Q (pull I w D) x = dot I D (push Q w x) := by
  simp only [dot, pull, push, sum_mul, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun q _ => by ring

theorem apply_mix (Q I : Finset ℕ) (w C : ℕ → ℕ → ℝ) (x : ℕ → ℝ) (q : ℕ) :
    applyC Q (mix I w C) x q = pull I w (applyC I C (push Q w x)) q := by
  unfold applyC mix pull
  simp only [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  simp only [mul_sum, push, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun v _ => by ring

theorem bil_push (Q I : Finset ℕ) (w C : ℕ → ℕ → ℝ) (x y : ℕ → ℝ) :
    bil Q (mix I w C) x y = bil I C (push Q w x) (push Q w y) := by
  rw [bil_dot, bil_dot]
  have he : applyC Q (mix I w C) y = pull I w (applyC I C (push Q w y)) :=
    funext (apply_mix Q I w C y)
  rw [he, show dot Q x (pull I w (applyC I C (push Q w y))) =
    dot Q (pull I w (applyC I C (push Q w y))) x from
      sum_congr rfl fun _ _ => mul_comm _ _, dot_push]
  exact sum_congr rfl fun _ _ => mul_comm _ _

private theorem one_weight {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < a → 0 < b) (x v : ℝ) :
    2*v*(a*x) - v^2*(a*b) ≤ a/b*x^2 := by
  rcases ha.eq_or_lt with h|h
  · rw [← h]
    simp
  · have h₁ := hb h
    field_simp
    nlinarith only [mul_nonneg ha (sq_nonneg (x-b*v))]

private theorem bin_square (hw : Split Q I w) (hr : Capacity Q I w r t)
    (x : ℕ → ℝ) {i : ℕ} (hi : i ∈ I) :
    (push Q w x i)^2/t i ≤ ∑ q ∈ Q, w q i / r q i * x q ^ 2 := by
  let v := push Q w x i / t i
  have ht := hr.tpos i hi
  calc
    _ = 2*v*push Q w x i - v^2*t i := by unfold v; field_simp; ring
    _ ≤ 2*v*push Q w x i - v^2*(∑ q ∈ Q, w q i * r q i) :=
      sub_le_sub_left (mul_le_mul_of_nonneg_left (hr.cost i hi) (sq_nonneg _)) _
    _ ≤ _ := by
      rw [push, mul_sum, mul_sum, ← sum_sub_distrib]
      exact sum_le_sum fun q hq =>
        one_weight (hw.nonneg q hq i hi) (hr.positive q hq i hi) _ _

theorem diag_push (hw : Split Q I w) (hr : Capacity Q I w r t) (x : ℕ → ℝ) :
    diag I t (push Q w x) ≤ diag Q (allowance I w r) x := by
  refine (sum_le_sum (s:=I) (fun i hi => bin_square hw hr x hi)).trans_eq ?_
  rw [sum_comm]
  refine sum_congr rfl fun q _ => ?_
  rw [← sum_mul, allowance, div_inv_eq_mul, mul_comm]

theorem form_push (hw : Split Q I w) (hr : Capacity Q I w r t)
    (D : ℕ → ℝ) (C : ℕ → ℕ → ℝ) (x : ℕ → ℝ) :
    form Q (allowance I w r) (pull I w D) (mix I w C) x ≤ form I t D C (push Q w x) := by
  rw [form, form, dot_push, bil_push]
  exact add_le_add (sub_le_sub_left (diag_push hw hr x) _) le_rfl

end Ptwo.Gram
