import Ptwo.GramBasic
import Mathlib.Topology.Order.Compact

/-!
# Existence of a maximizing nonnegative multiplier

A finite support can contain redundant constraints. The coordinate
d = 1 supplies a quadratic penalty for the nonnegative moment
∑ J_q a_q. This confines every relevant coordinate to a compact box.
Multipliers with J_q = 0 can be set to zero without decreasing the
dual objective.
-/

noncomputable section
open Finset
namespace Ptwo.Gram

variable {S Q : Finset ℕ} {g a : ℕ → ℝ} {A : ℝ}

theorem moment_nonneg (h : Data S Q g) (ha : Positive Q a) :
    0 ≤ moment S Q g a :=
  sum_nonneg fun q hq => mul_nonneg (J_nonneg h q) (ha q hq)

theorem linear_upper (S : Finset ℕ) (g : ℕ → ℝ) (ha : Positive Q a) (A : ℝ) :
    linear S Q g A a ≤ A / G S g * moment S Q g a := by
  unfold moment linear
  rw [mul_sum]
  refine sum_le_sum fun q hq => ?_
  have hp : 0 ≤ penalty A q := le_max_right _ _
  unfold delta
  exact (mul_le_mul_of_nonneg_right (sub_le_self _ hp) (ha q hq)).trans_eq (by ring)

theorem vector_one (h : Data S Q g) (a : ℕ → ℝ) :
    vector S Q g a 1 = moment S Q g a / G S g := by
  rw [moment, div_eq_mul_inv, sum_mul]
  refine sum_congr rfl fun q hq => ?_
  simp only [feature, indicator, ite_eq_right (h.prime q hq).not_dvd_one, sub_zero]
  ring

theorem quad_lower (h : Data S Q g) (a : ℕ → ℝ) :
    g 1 * (moment S Q g a / G S g)^2 ≤ quad S Q g a := by
  rw [← vector_one h, sq, ← mul_assoc]
  unfold quad pairing
  refine single_le_sum (f := fun d => g d * vector S Q g a d * vector S Q g a d) ?_ h.one
  intro d hd
  rw [mul_assoc, ← sq]
  exact mul_nonneg (h.pos d hd).le (sq_nonneg _)

def radius (S : Finset ℕ) (g : ℕ → ℝ) (A : ℝ) := 2*A*G S g / g 1

def cap (S : Finset ℕ) (g : ℕ → ℝ) (A : ℝ) (q : ℕ) := radius S g A / J S g q

private theorem radius_nonneg (h : Data S Q g) (hA : 0 ≤ A) : 0 ≤ radius S g A := by
  have hG := G_pos h
  have h₁ := h.pos 1 h.one
  unfold radius
  positivity

private theorem outside (h : Data S Q g) (ha : Positive Q a)
    (hb : radius S g A ≤ moment S Q g a) :
    functional S Q g A a ≤ 0 := by
  have hG := G_pos h
  have h₁ := h.pos 1 h.one
  have hb' := (div_le_iff₀ h₁).mp hb
  have hx : 2 * (A / G S g * moment S Q g a) ≤ g 1 * (moment S Q g a / G S g)^2 := by
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_right hb' (moment_nonneg h ha)]
  unfold functional
  linarith only [linear_upper S g ha A, hx, quad_lower h a]

def clip (S Q : Finset ℕ) (g a : ℕ → ℝ) (q : ℕ) :=
  if q ∈ Q ∧ J S g q ≠ 0 then a q else 0

private theorem clip_in (h : Data S Q g) (hA : 0 ≤ A) (ha : Positive Q a)
    (hb : moment S Q g a ≤ radius S g A) :
    clip S Q g a ∈ Set.Icc 0 (cap S g A) := by
  constructor
  · intro q
    unfold clip
    split
    · rename_i he
      exact ha q he.1
    · exact le_rfl
  · intro q
    unfold clip cap
    split
    · rename_i he
      rw [le_div_iff₀ ((J_nonneg h q).lt_of_ne he.2.symm), mul_comm]
      have hl : J S g q * a q ≤ moment S Q g a :=
        single_le_sum (fun p hp => mul_nonneg (J_nonneg h p) (ha p hp)) he.1
      exact hl.trans hb
    · exact div_nonneg (radius_nonneg h hA) (J_nonneg h q)

private theorem clip_ge (h : Data S Q g) (ha : Positive Q a) (A : ℝ) :
    functional S Q g A a ≤ functional S Q g A (clip S Q g a) := by
  have hv : ∀ d ∈ S, vector S Q g (clip S Q g a) d = vector S Q g a d := by
    intro d hd
    refine sum_congr rfl fun q hq => ?_
    by_cases hj : J S g q = 0
    · simp only [feature_missing h hq hj hd, mul_zero]
    · simp [clip,hq,hj]
  have he : quad S Q g (clip S Q g a) = quad S Q g a := by
    exact sum_congr rfl fun d hd => by rw [hv d hd]
  unfold functional
  rw [he]
  refine sub_le_sub_right ?_ _
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine sum_le_sum fun q hq => ?_
  by_cases hj : J S g q = 0
  · have h₀ : 0 ≤ penalty A q := le_max_right _ _
    simp only [clip, hj, ne_eq, not_true_eq_false, and_false, ite_false, mul_zero, delta,
      zero_div, zero_sub]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr h₀) (ha q hq)
  · simp [clip,hq,hj]

private theorem continuous_functional (S Q : Finset ℕ) (g : ℕ → ℝ) (A : ℝ) :
    Continuous (functional S Q g A) := by
  unfold functional linear quad pairing vector
  fun_prop

theorem maximizing (h : Data S Q g) (hA : 0 ≤ A) :
    ∃ a, Maximizes S Q g A a := by
  have hzero : (0 : ℕ → ℝ) ∈ Set.Icc 0 (cap S g A) :=
    ⟨le_rfl, fun q => div_nonneg (radius_nonneg h hA) (J_nonneg h q)⟩
  obtain ⟨a, ha, hm⟩ := isCompact_Icc.exists_isMaxOn ⟨0,hzero⟩
    (continuous_functional S Q g A).continuousOn
  refine ⟨a, fun q _ => ha.1 q, ?_⟩
  intro b hb
  rcases le_total (moment S Q g b) (radius S g A) with hsmall|hlarge
  · exact (clip_ge h hb A).trans (hm (clip_in h hA hb hsmall))
  · have h₀ : functional S Q g A 0 = 0 := by
      simp [functional, linear, quad, pairing, vector]
    exact (outside h hb hlarge).trans (h₀.symm.trans_le (hm hzero))

end Ptwo.Gram
