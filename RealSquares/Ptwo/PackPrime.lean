import Ptwo.Pack

/-! Exact conversion between reciprocal prime mass and the widths of
normalized Mertens cells, for direct and square-root coordinates. -/
noncomputable section
open Finset Real
namespace Ptwo.Pack

def l (d : ℝ) (q : ℕ) := T q / d
def r (d : ℝ) (q : ℕ) := right q / d
def leftRoot (d : ℝ) (q : ℕ) := Real.sqrt (l d q)
def rightRoot (d : ℝ) (q : ℕ) := Real.sqrt (r d q)

variable {Q : Finset ℕ} {q v : ℕ} {d a b : ℝ}

lemma lpos (hd : 0 < d) (q : ℕ) : 0 < l d q := div_pos (T_pos _) hd
lemma rpos (hd : 0 < d) (hq : q.Prime) : 0 < r d q :=
  div_pos ((T_pos _).trans (right_gt hq)) hd

lemma span (hd : 0 < d) (hq : q.Prime) : l d q < r d q :=
  div_lt_div_of_pos_right (right_gt hq) hd

lemma prime_sep (hd : 0 < d) (hq : q.Prime) (hv : q < v) : r d q ≤ l d v :=
  div_le_div_of_nonneg_right (right_le_T hq (by exact_mod_cast hv)) hd.le

lemma primeCells (hd : 0 < d) (hab : a ≤ b) (hp : ∀ q ∈ Q, q.Prime)
    (hl : ∀ q ∈ Q, a ≤ l d q) (hr : ∀ q ∈ Q, r d q ≤ b) :
    Cells Q (l d) (r d) a b :=
  ⟨hab,hl,hr,fun q hq => (span hd (hp q hq)).le,fun q hq _ _ => prime_sep hd (hp q hq)⟩

lemma root_pos (hd : 0 < d) (q : ℕ) : 0 < leftRoot d q :=
  Real.sqrt_pos_of_pos (lpos hd q)
lemma root_pos' (hd : 0 < d) (hq : q.Prime) : 0 < rightRoot d q :=
  Real.sqrt_pos_of_pos (rpos hd hq)

lemma root_span (hd : 0 < d) (hq : q.Prime) : leftRoot d q ≤ rightRoot d q :=
  Real.sqrt_le_sqrt (span hd hq).le

lemma rootCells (hd : 0 < d) (hab : a ≤ b) (hp : ∀ q ∈ Q, q.Prime)
    (hl : ∀ q ∈ Q, a ≤ leftRoot d q) (hr : ∀ q ∈ Q, rightRoot d q ≤ b) :
    Cells Q (leftRoot d) (rightRoot d) a b :=
  ⟨hab,hl,hr,fun q hq => root_span hd (hp q hq),
    fun q hq _ _ hv => Real.sqrt_le_sqrt (prime_sep hd (hp q hq) hv)⟩

lemma width (d : ℝ) (hp : q.Prime) : r d q - l d q = r d q / q := by
  rw [r,l,← sub_div,right_diff hp,right,factor]
  have hp₀ := prime_gt hp
  have hq : 0 < (q:ℝ) := by linarith
  rw [div_right_comm (T q * _)]
  congr 1
  field_simp

lemma root_width (hd : 0 < d) (hq : q.Prime) :
    rightRoot d q / q ≤ 2*(rightRoot d q - leftRoot d q) := by
  have h := root_pos' hd hq
  have he : rightRoot d q ^ 2 - leftRoot d q ^ 2 = rightRoot d q ^ 2 / q := by
    rw [rightRoot,leftRoot,Real.sq_sqrt (rpos hd hq).le,Real.sq_sqrt (lpos hd q).le,width d hq]
  apply le_of_mul_le_mul_left _ h
  rw [← mul_div_assoc,← sq,← he]
  nlinarith only [sq_nonneg (rightRoot d q - leftRoot d q)]

lemma charge_root (hd : 0 < d) (hq : q.Prime) {x B C : ℝ} (hx : x ≤ rightRoot d q)
    (hb : 0 ≤ B) (hc : 2*C ≤ x*B) :
    C/q ≤ (rightRoot d q-leftRoot d q)*B := by
  have hq₀ : 0 < (q:ℝ) := by exact_mod_cast hq.pos
  have ht := div_le_div_of_nonneg_right (hc.trans
    (mul_le_mul_of_nonneg_right hx hb)) hq₀.le
  rw [mul_div_assoc,← div_mul_eq_mul_div] at ht
  linarith only [ht,mul_le_mul_of_nonneg_right (root_width hd hq) hb]

lemma charge_linear (d : ℝ) (hq : q.Prime) {x B C : ℝ} (hx : x ≤ r d q)
    (hb : 0 ≤ B) (hc : C ≤ x*B) :
    C/q ≤ (r d q-l d q)*B := by
  rw [width d hq,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (hc.trans (mul_le_mul_of_nonneg_right hx hb))
    (Nat.cast_nonneg _)

end Ptwo.Pack
