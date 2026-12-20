import Ptwo.GramDefs
import Mathlib.Tactic.FieldSimp

/-! Centered divisibility features and their exact linear tests. -/

noncomputable section
open Finset
namespace Ptwo.Gram

variable {S Q : Finset ℕ} {g y a : ℕ → ℝ} {A : ℝ} {q : ℕ}

theorem G_pos (h : Data S Q g) : 0 < G S g := sum_pos h.pos ⟨1,h.one⟩

theorem J_nonneg (h : Data S Q g) (q : ℕ) : 0 ≤ J S g q :=
  mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun d hd => (h.pos d (mem_filter.mp hd).1).le)

theorem J_pos (h : Data S Q g) (hq : q ∈ Q) (ho : ∃ d ∈ S, q ∣ d) : 0 < J S g q := by
  obtain ⟨d, hd, he⟩ := ho
  exact mul_pos (by exact_mod_cast (h.prime q hq).pos)
    (sum_pos (fun j hj => h.pos j (mem_filter.mp hj).1) ⟨d, mem_filter.mpr ⟨hd,he⟩⟩)

theorem indicator_sum (S : Finset ℕ) (y : ℕ → ℝ) (q : ℕ) :
    ∑ d ∈ S, y d * indicator q d = J S y q := by
  unfold J indicator
  rw [sum_filter, mul_sum]
  refine sum_congr rfl fun d _ => ?_
  split <;> ring

theorem feature_sum (S : Finset ℕ) (g y : ℕ → ℝ) (q : ℕ) :
    ∑ d ∈ S, y d * feature S g q d = base S y * (J S g q / G S g) - J S y q := by
  simp only [feature, mul_sub, sum_sub_distrib, ← sum_mul, indicator_sum, base]

theorem feature_centered (h : Data S Q g) (q : ℕ) :
    ∑ d ∈ S, g d * feature S g q d = 0 := by
  rw [feature_sum, show base S g = G S g from rfl, mul_div_cancel₀ _ (G_pos h).ne', sub_self]

theorem feature_missing (h : Data S Q g) (hq : q ∈ Q) (hj : J S g q = 0)
    {d : ℕ} (hd : d ∈ S) : feature S g q d = 0 := by
  have hn : ¬ q ∣ d := fun e => (J_pos h hq ⟨d,hd,e⟩).ne' hj
  simp [feature, hj, indicator, hn]

theorem feature_iff (hy : base S y = A) (g : ℕ → ℝ) (q : ℕ) :
    delta S g A q ≤ ∑ d ∈ S, y d * feature S g q d ↔
      min A (Real.sqrt (Real.log q)) ≤ onePrime S y q := by
  rw [feature_sum, onePrime, hy, delta, mul_div_assoc, penalty, show J S y q = q * ∑ d ∈ S with q ∣ d, y d from rfl]
  rcases le_total A (Real.sqrt (Real.log q)) with h|h
  · rw [max_eq_right (sub_nonpos.mpr h), min_eq_left h]
    constructor <;> intro he <;> linarith only [he]
  · rw [max_eq_left (sub_nonneg.mpr h), min_eq_right h]
    constructor <;> intro he <;> linarith only [he]

theorem vector_pair (S Q : Finset ℕ) (g a y : ℕ → ℝ) :
    ∑ d ∈ S, y d * vector S Q g a d =
      ∑ q ∈ Q, a q * ∑ d ∈ S, y d * feature S g q d := by
  simp only [vector, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun q _ => sum_congr rfl fun d _ => mul_left_comm _ _ _

theorem vector_centered (h : Data S Q g) (a : ℕ → ℝ) :
    ∑ d ∈ S, g d * vector S Q g a d = 0 := by
  rw [vector_pair]
  simp [feature_centered h]

theorem pairing_nonneg (h : Data S Q g) (y : ℕ → ℝ) : 0 ≤ pairing S g y y := by
  unfold pairing
  exact sum_nonneg fun d hd => by
    rw [mul_assoc, ← sq]
    exact mul_nonneg (h.pos d hd).le (sq_nonneg _)

theorem quad_nonneg (h : Data S Q g) (a : ℕ → ℝ) : 0 ≤ quad S Q g a :=
  pairing_nonneg h _

theorem linear_le (hf : Feasible S Q A y) (ha : Positive Q a) (g : ℕ → ℝ) :
    linear S Q g A a ≤ ∑ d ∈ S, y d * vector S Q g a d := by
  rw [vector_pair]
  refine sum_le_sum fun q hq => ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left ((feature_iff hf.1 g q).mpr (hf.2 q hq)) (ha q hq)

theorem primal_base (h : Data S Q g) (A : ℝ) (a : ℕ → ℝ) :
    base S (primal S Q g A a) = A := by
  simp only [base, primal, mul_add, sum_add_distrib, ← sum_mul, vector_centered h, add_zero]
  exact mul_div_cancel₀ A (G_pos h).ne'

theorem primal_pair (h : Data S Q g) (A : ℝ) (a : ℕ → ℝ) (q : ℕ) :
    ∑ d ∈ S, primal S Q g A a d * feature S g q d =
      pairing S g (vector S Q g a) (feature S g q) := by
  calc
    _ = (A/G S g) * (∑ d ∈ S, g d * feature S g q d) +
        pairing S g (vector S Q g a) (feature S g q) := by
      rw [pairing, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun d _ => by unfold primal; ring
    _ = _ := by rw [feature_centered h, mul_zero, zero_add]

end Ptwo.Gram
