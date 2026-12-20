import Ptwo.GramSuper
import Ptwo.GramTransport

/-!
# Pointwise comparisons for split prime cells

Each prime has a unit mass distribution on the fine bins. The diagonal
uses the averaged self-interaction, so the same statement also handles
a prime sent wholly to one bin. Only occupied bins require comparisons.
-/

noncomputable section
open Finset
namespace Ptwo.Gram

structure SplitBounds (S Q : Finset ℕ) (g : ℕ → ℝ) (A : ℝ) (I : Finset ℕ)
    (w r : ℕ → ℕ → ℝ) (D : ℕ → ℝ) (C : ℕ → ℕ → ℝ) : Prop where
  drift : ∀ q ∈ Q, ∀ i ∈ I, 0 < w q i → delta S g A q ≤ J S g q * D i
  diagonal : ∀ q ∈ Q, ∀ i ∈ I, 0 < w q i →
    J S g q ^ 2 / G S g - q * J S g q ≤ J S g q ^ 2 * (mix I w C q q - 1/r q i)
  mixed : ∀ q ∈ Q, ∀ v ∈ Q, q ≠ v →
    ∀ i ∈ I, 0 < w q i → ∀ j ∈ I, 0 < w v j →
      J S g q * J S g v / G S g - Hpair S g q v ≤ J S g q * J S g v * C i j

variable {S Q I : Finset ℕ} {g t D u z h : ℕ → ℝ} {w r C : ℕ → ℕ → ℝ}
  {A B η : ℝ}

theorem split_upper (hw : Split Q I w) {q : ℕ} (hq : q ∈ Q) (f : ℕ → ℝ)
    {a : ℝ} (hf : ∀ i ∈ I, 0 < w q i → a ≤ f i) :
    a ≤ ∑ i ∈ I, w q i * f i := by
  calc
    _ = ∑ i ∈ I, w q i * a := by rw [← sum_mul, hw.unit q hq, one_mul]
    _ ≤ _ := by
      refine sum_le_sum fun i hi => ?_
      rcases (hw.nonneg q hq i hi).eq_or_lt with he|he
      · rw [← he, zero_mul, zero_mul]
      · exact mul_le_mul_of_nonneg_left (hf i hi he) he.le

theorem mix_nonneg (hw : Split Q I w) (hc : MatrixOK I C)
    {q v : ℕ} (hq : q ∈ Q) (hv : v ∈ Q) : 0 ≤ mix I w C q v :=
  sum_nonneg fun i hi => mul_nonneg (hw.nonneg q hq i hi)
    (sum_nonneg fun j hj => mul_nonneg (hw.nonneg v hv j hj) (hc.nonneg i hi j hj))

theorem split_envelope (hw : Split Q I w) (hb : SplitBounds S Q g A I w r D C) :
    Envelope S Q g A (allowance I w r) (pull I w D) (mix I w C) := by
  constructor
  · intro q hq
    refine (split_upper hw hq _ (hb.drift q hq)).trans_eq ?_
    rw [pull, mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  · intro q hq
    refine (split_upper hw hq _ (hb.diagonal q hq)).trans_eq ?_
    have he : ∑ i ∈ I, w q i * (mix I w C q q - 1 / r q i) =
        mix I w C q q - 1 / allowance I w r q := by
      simp only [mul_sub, sum_sub_distrib, ← sum_mul, hw.unit q hq, one_mul,
        allowance, div_eq_mul_inv, inv_inv]
    rw [← he, mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  · intro q hq v hv hqv
    refine (split_upper hw hq
      (fun i => ∑ j ∈ I, w v j * (J S g q * J S g v * C i j))
      (fun i hi hqi => split_upper hw hv _ (hb.mixed q hq v hv hqv i hi hqi))).trans_eq ?_
    simp only [mix, pull, mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

theorem split_construct (hs : Data S Q g) (hA : 0 ≤ A) (hw : Split Q I w)
    (hr : Capacity Q I w r t) (hb : SplitBounds S Q g A I w r D C)
    (hf : ∀ x, form I t D C x ≤ B) :
    ∃ y, Feasible S Q A y ∧ obj S g y ≤ A^2/G S g + B :=
  of_form_bound hs hA (split_envelope hw hb)
    (fun x _ => (form_push hw hr D C x).trans (hf _))

theorem split_super (hs : Data S Q g) (hA : 0 ≤ A) (hw : Split Q I w)
    (hr : Capacity Q I w r t) (hb : SplitBounds S Q g A I w r D C)
    (hc : MatrixOK I C) (hd : Positive I D) (hu : ∀ i ∈ I, 0 < u i)
    (hsup : ∀ i ∈ I, D i + applyC I C u i ≤ u i/t i) :
    ∃ y, Feasible S Q A y ∧ obj S g y ≤ A^2/G S g + dot I D u :=
  split_construct hs hA hw hr hb (super_bound hc hd hu hsup)

theorem split_six (hs : Data S Q g) (hA : 0 ≤ A) (hw : Split Q I w)
    (hr : Capacity Q I w r t) (hb : SplitBounds S Q g A I w r D C)
    (hc : MatrixOK I C) (hh : ∀ i ∈ I, 0 < h i) (hrow : RowTest I t C h η)
    (hη : η < 1) :
    ∃ y, Feasible S Q A y ∧ obj S g y ≤ A^2/G S g + six I t D C η :=
  split_construct hs hA hw hr hb (six_bound hc hr.tpos hh hrow hη D)

end Ptwo.Gram
