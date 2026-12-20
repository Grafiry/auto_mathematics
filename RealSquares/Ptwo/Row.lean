import Ptwo.GramEnvelope

/-! A pointwise Schur estimate for the unnormalized dual. The bound may
vary with the row. This is useful when many drifts vanish. -/
noncomputable section
open Finset
namespace Ptwo.Row
open Gram

structure Data (S Q : Finset ℕ) (g : ℕ → ℝ) (b : ℝ) (U : ℕ → ℝ)
    (V : ℕ → ℕ → ℝ) : Prop where
  data : Gram.Data S Q g
  budget : 1/G S g ≤ b
  positive : ∀ q ∈ Q, 0 < U q
  upper : ∀ q ∈ Q, J S g q ≤ U q
  lower : ∀ q ∈ Q, ∀ v ∈ Q, q ≠ v → V q v ≤ Hpair S g q v
  nn : ∀ q ∈ Q, ∀ v ∈ Q, 0 ≤ V q v
  sym : ∀ q ∈ Q, ∀ v ∈ Q, V q v = V v q
  ps : ∀ q ∈ Q, ∀ v ∈ Q, V q v ≤ U q * U v * b

def slope (A b : ℝ) (U : ℕ → ℝ) (q : ℕ) :=
  max (A*b - penalty A q / U q) 0

def kernel (b : ℝ) (U : ℕ → ℝ) (V : ℕ → ℕ → ℝ) (q v : ℕ) :=
  b - V q v / (U q * U v)

def scale (b : ℝ) (U : ℕ → ℝ) (q : ℕ) := ((q:ℝ)/U q - b)⁻¹
def vec (U h : ℕ → ℝ) (q : ℕ) := h q * U q / q

def load (Q : Finset ℕ) (b : ℝ) (U : ℕ → ℝ) (V : ℕ → ℕ → ℝ) (h : ℕ → ℝ) (q : ℕ) :=
  b*U q/q + (∑ v ∈ Q, (b*U v - V q v/U q) * h v / v) / h q

def extra (A b : ℝ) (U eta : ℕ → ℝ) (q : ℕ) :=
  U q * slope A b U q ^ 2 / (1-eta q)

variable {S Q : Finset ℕ} {g U h eta : ℕ → ℝ} {b A : ℝ}
  {V : ℕ → ℕ → ℝ} (d : Data S Q g b U V)
include d

lemma budget_pos : 0 < b := lt_of_lt_of_le (one_div_pos.mpr (G_pos d.data)) d.budget
lemma qpos {q : ℕ} (hq : q ∈ Q) : 0 < (q:ℝ) := by exact_mod_cast (d.data.prime q hq).pos

theorem matrix : MatrixOK Q (kernel b U V) := by
  constructor
  · intro q hq v hv
    rw [kernel,kernel,d.sym _ hq _ hv,mul_comm (U q)]
  · intro q hq v hv
    rw [kernel,sub_nonneg,div_le_iff₀ (mul_pos (d.positive q hq) (d.positive v hv)),mul_comm b]
    exact d.ps q hq v hv

theorem envelope (hA : 0 ≤ A) : Envelope S Q g A (scale b U) (slope A b U) (kernel b U V) := by
  have hb := d.budget
  constructor
  · intro q hq
    have hJ := J_nonneg d.data q
    have hp := d.positive _ hq
    have hv : 0 ≤ penalty A q := le_max_right _ _
    apply le_trans _ (mul_le_mul_of_nonneg_left (le_max_left _ _) hJ)
    have h₁ := mul_le_mul_of_nonneg_left hb (mul_nonneg hA hJ)
    have h₂ : J S g q * (penalty A q / U q) ≤ penalty A q := by
      rw [← mul_div_assoc,div_le_iff₀ hp,mul_comm]
      exact mul_le_mul_of_nonneg_left (d.upper q hq) hv
    unfold delta
    rw [← mul_div_assoc, mul_one] at h₁
    linarith only [h₁,h₂]
  · intro q hq
    have h₁ := mul_le_mul_of_nonneg_left hb (sq_nonneg (J S g q))
    have h₂ : J S g q ^ 2 * (q / U q) ≤ q * J S g q := by
      rw [← mul_div_assoc,div_le_iff₀ (d.positive _ hq)]
      have hu := mul_le_mul_of_nonneg_left (d.upper q hq)
        (mul_nonneg (qpos d hq).le (J_nonneg d.data q))
      linarith only [hu]
    have h₃ := mul_nonneg (sq_nonneg (J S g q)) ((matrix d).nonneg q hq q hq)
    rw [← mul_div_assoc,mul_one] at h₁
    rw [scale,one_div,inv_inv]
    linarith only [h₁,h₂,h₃]
  · intro q hq v hv hqv
    have hm := mul_le_mul (d.upper q hq) (d.upper v hv) (J_nonneg d.data v) (d.positive _ hq).le
    have h₁ := mul_le_mul_of_nonneg_left hb (mul_nonneg (J_nonneg d.data q) (J_nonneg d.data v))
    have h₂ : J S g q * J S g v * (V q v / (U q * U v)) ≤ V q v := by
      rw [← mul_div_assoc,div_le_iff₀ (mul_pos (d.positive q hq) (d.positive v hv)),mul_comm]
      exact mul_le_mul_of_nonneg_left hm (d.nn _ hq _ hv)
    rw [← mul_div_assoc,mul_one] at h₁
    rw [kernel]
    linarith only [h₁,h₂,d.lower q hq v hv hqv]

lemma load_eq (h : ℕ → ℝ) {q : ℕ} (hq : q ∈ Q) :
    load Q b U V h q =
      b*U q/q + applyC Q (kernel b U V) (vec U h) q / h q := by
  unfold load applyC
  congr 2
  refine sum_congr rfl fun v hv => ?_
  have h₁ := d.positive q hq
  have h₂ := d.positive v hv
  have h₃ := qpos d hv
  unfold kernel vec
  field_simp

omit d in
private lemma square {x u p h z D b e : ℝ} (hu : 0 < u) (hp : 0 < p)
    (hh : 0 < h) (he : e < 1) (hz : b*u/p + z/h ≤ e) :
    2*(D*x) - x^2/((p/u-b)⁻¹) + x^2/(h*u/p)*z ≤ u*D^2/(1-e)/p := by
  have h₁ : p*z ≤ e*p*h - b*u*h := by
    field_simp at hz
    linarith only [hz]
  have h₂ : 0 < 1-e := by linarith
  have heq : 2*(D*x) - x^2/((p/u-b)⁻¹) + x^2/(h*u/p)*z ≤
      2*(D*x) - x^2*(p*(1-e)/u) := by
    rw [div_inv_eq_mul]
    field_simp
    linarith only [mul_le_mul_of_nonneg_left h₁ (sq_nonneg x)]
  apply heq.trans
  field_simp
  nlinarith only [sq_nonneg (x*p*(1-e)-D*u)]

theorem estimate (hA : 0 ≤ A) (hh : ∀ q ∈ Q, 0 < h q)
    (heta : ∀ q ∈ Q, eta q < 1)
    (hm : ∀ q ∈ Q, load Q b U V h q ≤ eta q) :
    ∃ y, Feasible S Q A y ∧ obj S g y ≤
      A^2*b + ∑ q ∈ Q, extra A b U eta q / q := by
  have hu : ∀ q ∈ Q, 0 < vec U h q :=
    fun q hq => div_pos (mul_pos (hh q hq) (d.positive q hq)) (qpos d hq)
  have hb : ∀ x, Positive Q x → form Q (scale b U) (slope A b U) (kernel b U V) x ≤
      ∑ q ∈ Q, extra A b U eta q / q := by
    intro x _
    unfold form
    apply (add_le_add le_rfl (row_bound (matrix d) hu x)).trans
    unfold dot Gram.diag
    rw [mul_sum,← sum_sub_distrib,← sum_add_distrib]
    refine sum_le_sum fun q hq => ?_
    have hl := hm q hq
    rw [load_eq d h hq] at hl
    exact square (d.positive q hq) (qpos d hq) (hh q hq) (heta q hq) hl
  obtain ⟨y,hy,ho⟩ := of_form_bound d.data hA (envelope d hA) hb
  have h₀ := mul_le_mul_of_nonneg_left d.budget (sq_nonneg A)
  rw [← mul_div_assoc,mul_one] at h₀
  exact ⟨y,hy,ho.trans (add_le_add h₀ le_rfl)⟩
end Ptwo.Row
