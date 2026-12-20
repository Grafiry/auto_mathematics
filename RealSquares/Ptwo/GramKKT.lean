import Ptwo.GramCompact
import Ptwo.GramWeak

/-!
# Attainment of the quadratic minimum

A positive coordinate perturbation proves feasibility. Simultaneous
contraction of all multipliers gives the remaining direction of the
value inequality. Both perturbations use exact quadratic identities.
-/

noncomputable section
open Finset
namespace Ptwo.Gram

variable {S Q : Finset ℕ} {g a : ℕ → ℝ} {A : ℝ} {q : ℕ}

private theorem direction {x y : ℝ} (hy : 0 ≤ y)
    (h : ∀ t : ℝ, 0 < t → t ≤ 1 → 2*t*x ≤ t^2*y) : x ≤ 0 := by
  by_contra! hx
  let t := x / (x+y+1)
  have ht : 0 < t := by unfold t; positivity
  have ht' : t ≤ 1 := (div_le_one (by positivity : 0 < x+y+1)).mpr (by linarith)
  have hl : 2*x ≤ t*y := by
    apply le_of_mul_le_mul_left _ ht
    nlinarith only [h t ht ht']
  have hu : t*y ≤ x := by
    unfold t
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  linarith only [hl,hu,hx]

def increment (a : ℕ → ℝ) (q : ℕ) (t : ℝ) (i : ℕ) := a i + if i = q then t else 0

private theorem inc_linear (hq : q ∈ Q) (S : Finset ℕ) (g a : ℕ → ℝ) (A t : ℝ) :
    linear S Q g A (increment a q t) = linear S Q g A a + delta S g A q * t := by
  simp [linear, increment, mul_add, sum_add_distrib, mul_ite, hq]

private theorem inc_vector (hq : q ∈ Q) (S : Finset ℕ) (g a : ℕ → ℝ) (t : ℝ) (d : ℕ) :
    vector S Q g (increment a q t) d = vector S Q g a d + t * feature S g q d := by
  simp [vector, increment, add_mul, sum_add_distrib, ite_mul, hq]

private theorem inc_quad (hq : q ∈ Q) (S : Finset ℕ) (g a : ℕ → ℝ) (t : ℝ) :
    quad S Q g (increment a q t) = quad S Q g a +
      2*t * pairing S g (vector S Q g a) (feature S g q) +
      t^2 * pairing S g (feature S g q) (feature S g q) := by
  unfold quad pairing
  rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun d _ => by rw [inc_vector hq]; ring

theorem feasible_optimum (h : Data S Q g) (hm : Maximizes S Q g A a) :
    Feasible S Q A (primal S Q g A a) := by
  have hb := primal_base h A a
  refine ⟨hb, fun q hq => (feature_iff hb g q).mp ?_⟩
  rw [primal_pair h, ← sub_nonpos]
  refine direction (pairing_nonneg h (feature S g q)) ?_
  intro t ht _
  have hp : Positive Q (increment a q t) := by
    intro i hi
    exact add_nonneg (hm.1 i hi) (by split <;> positivity)
  have he := hm.2 _ hp
  rw [functional, functional, inc_linear hq, inc_quad hq] at he
  linarith only [he]

private theorem scale_linear (S Q : Finset ℕ) (g a : ℕ → ℝ) (A t : ℝ) :
    linear S Q g A (fun q => t*a q) = t * linear S Q g A a := by
  unfold linear
  rw [mul_sum]
  exact sum_congr rfl fun q _ => mul_left_comm _ _ _

private theorem scale_quad (S Q : Finset ℕ) (g a : ℕ → ℝ) (t : ℝ) :
    quad S Q g (fun q => t*a q) = t^2 * quad S Q g a := by
  have he : ∀ d, vector S Q g (fun q => t*a q) d = t * vector S Q g a d := by
    intro d
    unfold vector
    rw [mul_sum]
    exact sum_congr rfl fun q _ => mul_assoc _ _ _
  unfold quad pairing
  rw [mul_sum]
  exact sum_congr rfl fun d _ => by rw [he]; ring

theorem complementary (h : Data S Q g) (hm : Maximizes S Q g A a) :
    quad S Q g a = linear S Q g A a := by
  apply le_antisymm
  · rw [← sub_nonpos]
    refine direction (quad_nonneg h a) ?_
    intro t _ ht
    have hp : Positive Q (fun q => (1-t)*a q) :=
      fun q hq => mul_nonneg (sub_nonneg.mpr ht) (hm.1 q hq)
    have he := hm.2 _ hp
    rw [functional, functional, scale_linear, scale_quad] at he
    linarith only [he]
  · have he := weak h (feasible_optimum h hm) hm.1
    rw [functional, primal_obj h] at he
    linarith only [he]

theorem attained (h : Data S Q g) (hm : Maximizes S Q g A a) :
    obj S g (primal S Q g A a) = A^2/G S g + functional S Q g A a := by
  rw [primal_obj h, functional, complementary h hm]
  ring

end Ptwo.Gram
