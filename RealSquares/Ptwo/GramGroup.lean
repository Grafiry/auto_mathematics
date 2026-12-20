import Ptwo.GramSplit

/-!
# Deterministic groups and coarse rows

A group index is a map on the finite fine index set. The pullback
matrix is constant on each rectangle of groups. All identities use
the original fine indices, so empty coarse groups are allowed.
-/

noncomputable section
open Finset
namespace Ptwo.Gram

def Groups (I B : Finset ℕ) (b : ℕ → ℕ) := ∀ i ∈ I, b i ∈ B

def assign (b : ℕ → ℕ) (i j : ℕ) : ℝ := if b i = j then 1 else 0

def groupSum (I : Finset ℕ) (b : ℕ → ℕ) (x : ℕ → ℝ) (j : ℕ) :=
  ∑ i ∈ I with b i = j, x i

def liftC (b : ℕ → ℕ) (C : ℕ → ℕ → ℝ) (i j : ℕ) := C (b i) (b j)

variable {I B : Finset ℕ} {b : ℕ → ℕ} {t D h z : ℕ → ℝ} {C : ℕ → ℕ → ℝ} {η : ℝ}

theorem split_assign (hb : Groups I B b) : Split I B (assign b) := by
  constructor
  · intro i _ j _
    unfold assign; split <;> norm_num
  · intro i hi
    simp [assign, hb i hi]

theorem push_assign (I : Finset ℕ) (b : ℕ → ℕ) (x : ℕ → ℝ) :
    push I (assign b) x = groupSum I b x := by
  funext j
  simp [push, groupSum, assign, sum_filter]

theorem pull_assign (hb : Groups I B b) (x : ℕ → ℝ) {i : ℕ} (hi : i ∈ I) :
    pull B (assign b) x i = x (b i) := by simp [pull, assign, hb i hi]

theorem mix_assign (hb : Groups I B b) (C : ℕ → ℕ → ℝ) {i j : ℕ}
    (hi : i ∈ I) (hj : j ∈ I) : mix B (assign b) C i j = C (b i) (b j) := by
  simp [mix, pull, assign, hb i hi, hb j hj]

theorem lift_matrix (hb : Groups I B b) (hc : MatrixOK B C) : MatrixOK I (liftC b C) :=
  ⟨fun i hi j hj => hc.symm _ (hb i hi) _ (hb j hj),
    fun i hi j hj => hc.nonneg _ (hb i hi) _ (hb j hj)⟩

theorem group_test (hb : Groups I B b) (x F : ℕ → ℝ) :
    ∑ i ∈ I, x i * F (b i) = ∑ j ∈ B, groupSum I b x j * F j := by
  rw [← sum_fiberwise_of_maps_to hb]
  refine sum_congr rfl fun j _ => ?_
  rw [groupSum, sum_mul]
  exact sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]

theorem group_scaled (I : Finset ℕ) (b : ℕ → ℕ) (t z : ℕ → ℝ) :
    groupSum I b (scaled t (z ∘ b)) = scaled (groupSum I b t) z := by
  funext j
  unfold groupSum scaled
  rw [sum_mul]
  exact sum_congr rfl fun i hi => by rw [Function.comp_apply, (mem_filter.mp hi).2]

theorem group_add_scaled (I : Finset ℕ) (b : ℕ → ℕ) (t D z : ℕ → ℝ) :
    groupSum I b (scaled t (D + z ∘ b)) =
      groupSum I b (scaled t D) + scaled (groupSum I b t) z := by
  rw [← group_scaled]
  funext j
  simp only [groupSum, scaled, Pi.add_apply, mul_add, sum_add_distrib]

theorem group_energy (hb : Groups I B b) (t z : ℕ → ℝ) :
    energy I t (z ∘ b) = energy B (groupSum I b t) z :=
  group_test hb t (fun j => z j ^ 2)

theorem group_dot (hb : Groups I B b) (x z : ℕ → ℝ) :
    dot I x (z ∘ b) = dot B (groupSum I b x) z :=
  group_test hb x z

theorem group_apply (hb : Groups I B b) (C : ℕ → ℕ → ℝ) (x : ℕ → ℝ) :
    applyC I (liftC b C) x = applyC B C (groupSum I b x) ∘ b := by
  funext i
  simp only [applyC, liftC, Function.comp_apply]
  simp_rw [mul_comm (C _ _)]
  exact group_test hb x (C (b i))

theorem group_step (hb : Groups I B b) (C : ℕ → ℕ → ℝ) (t D : ℕ → ℝ) :
    step I t (liftC b C) D = applyC B C (groupSum I b (scaled t D)) ∘ b :=
  group_apply hb C _

theorem group_step_lift (hb : Groups I B b) (C : ℕ → ℕ → ℝ) (t z : ℕ → ℝ) :
    step I t (liftC b C) (z ∘ b) = step B (groupSum I b t) C z ∘ b := by
  rw [group_step hb, group_scaled]
  rfl

theorem group_row (hb : Groups I B b) (hr : RowTest B (groupSum I b t) C h η) :
    RowTest I t (liftC b C) (h ∘ b) η := by
  intro i hi
  rw [group_apply hb, group_scaled]
  exact hr _ (hb i hi)

theorem group_pairCost (hb : Groups I B b) (C : ℕ → ℕ → ℝ) (t D : ℕ → ℝ) :
    pairCost I t (liftC b C) D = energy I t D +
      dot B (groupSum I b (scaled t D)) (applyC B C (groupSum I b (scaled t D))) := by
  rw [pairCost, group_step hb, group_dot hb]

theorem group_lift_pairCost (hb : Groups I B b) (C : ℕ → ℕ → ℝ) (t z : ℕ → ℝ) :
    pairCost I t (liftC b C) (z ∘ b) = pairCost B (groupSum I b t) C z := by
  rw [group_pairCost hb, group_energy hb, group_scaled]
  rfl

end Ptwo.Gram
