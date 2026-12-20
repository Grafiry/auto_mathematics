import Ptwo.LogConcave
import Ptwo.Row
import Ptwo.PackPrime
import Ptwo.CellMassRefined

/-! Conditions for charging the earlier marked primes. The support consists
only of squarefree divisors with the stated earlier prime factors. -/
noncomputable section
open Finset
namespace Ptwo.Early
open Gram Pack

structure Input (S Q : Finset ℕ) (g : ℕ → ℝ) (j : ℝ → ℝ)
    (b t z d pmin : ℝ) : Prop where
  data : Gram.Data S Q g
  bp : 0 < b
  tp : 0 < t
  zp : 0 < z
  dp : 0 < d
  pp : 0 < pmin
  cell : Pack.Cells Q (leftRoot t) (rightRoot t) (1/4) 1
  minp : ∀ q ∈ Q, pmin ≤ (q:ℝ)
  gap : ∀ q ∈ Q, Pack.r t q - Pack.l t q ≤ d/2
  mass : G S g = b * j z
  jp : ∀ q ∈ Q, 0 < J S g q
  cap : ∀ q ∈ Q, J S g q ≤ G S g
  low : ∀ q ∈ Q, b*j (z-Pack.r t q) ≤ J S g q
  up : ∀ q ∈ Q, ∀ w ∈ Set.Icc (leftRoot t q) (rightRoot t q),
    J S g q ≤ b * (j (z-w^2)+d)
  pair : ∀ q ∈ Q, ∀ v ∈ Q, q ≠ v →
    b * j (z-Pack.r t q-Pack.r t v) ≤ Hpair S g q v

def lower (j : ℝ → ℝ) (b t z : ℝ) (q v : ℕ) :=
  b * j (z-Pack.r t q-Pack.r t v)

def nload (S Q : Finset ℕ) (g : ℕ → ℝ) (j : ℝ → ℝ) (b t z : ℝ) :=
  Row.load Q (1/G S g) (J S g) (lower j b t z) (rightRoot t)

def eta (j : ℝ → ℝ) (z d pmin w : ℝ) :=
  1/pmin + (min 1.5 ((moment j z + 1.5*d)/j z) -
    moment j (z-w^2-d)/(j (z-w^2)+d))/w

def jUpper (j : ℝ → ℝ) (z d w : ℝ) := min 1 ((j (z-w^2)+d)/j z)

variable {S Q : Finset ℕ} {g : ℕ → ℝ} {ρ : ℝ → ℝ} {b t z d pmin : ℝ}
  {q v : ℕ} {x : ℝ}
variable (h : Dickman ρ) (u : Input S Q g (cumulative ρ) b t z d pmin)

include u

lemma rootbounds (hq : q ∈ Q) (hx : x ∈ Set.Icc (leftRoot t q) (rightRoot t q)) :
    1/4 ≤ x ∧ x ≤ 1 ∧ Pack.l t q ≤ x^2 ∧ x^2 ≤ Pack.r t q ∧ Pack.r t q ≤ x^2 + d/2 := by
  have hl := root_pos u.tp q
  have h₁ := pow_le_pow_left₀ hl.le hx.1 2
  have h₂ := pow_le_pow_left₀ (hl.le.trans hx.1) hx.2 2
  rw [leftRoot,Real.sq_sqrt (lpos u.tp q).le] at h₁
  rw [rightRoot,Real.sq_sqrt (rpos u.tp (u.data.prime _ hq)).le] at h₂
  exact ⟨(u.cell.lo _ hq).trans hx.1,hx.2.trans (u.cell.hi _ hq),h₁,h₂,
    by linarith only [h₁,u.gap _ hq]⟩

lemma jpos : 0 < cumulative ρ z := by
  have hh := G_pos u.data
  rw [u.mass] at hh
  exact pos_of_mul_pos_right hh u.bp.le

lemma ratio_le (hq : q ∈ Q) (hx : x ∈ Set.Icc (leftRoot t q) (rightRoot t q)) :
    J S g q / G S g ≤ jUpper (cumulative ρ) z d x := by
  apply le_min ((div_le_one (G_pos u.data)).mpr (u.cap q hq))
  rw [u.mass]
  apply (div_le_div_of_nonneg_right (u.up _ hq _ hx) (mul_pos u.bp (jpos u)).le).trans_eq
  exact mul_div_mul_left _ _ u.bp.ne'

include h
lemma row_data : Row.Data S Q g (1/G S g) (J S g) (lower (cumulative ρ) b t z) := by
  refine ⟨u.data,le_rfl,u.jp,fun _ _ => le_rfl,u.pair,?_,?_,?_⟩
  · intro q _ v _
    exact mul_nonneg u.bp.le (CellMass.j_nonneg h.profile _)
  · intro q _ v _
    rw [lower,lower,sub_right_comm]
  · intro q hq v hv
    rw [one_div,← div_eq_mul_inv,le_div_iff₀ (G_pos u.data),u.mass,lower]
    apply le_trans _ (mul_le_mul (u.low q hq) (u.low v hv)
      (mul_nonneg u.bp.le (CellMass.j_nonneg h.profile _)) (u.jp _ hq).le)
    rw [mul_mul_mul_comm, mul_mul_mul_comm b _ b]
    exact mul_le_mul_of_nonneg_left (h.pair
      (rpos u.tp (u.data.prime _ hq)).le (rpos u.tp (u.data.prime _ hv)).le _)
      (mul_nonneg u.bp.le u.bp.le)

lemma row_nn (hq : q ∈ Q) (hv : v ∈ Q) :
    0 ≤ 1/G S g*J S g v-lower (cumulative ρ) b t z q v/J S g q := by
  rw [sub_nonneg,div_le_iff₀ (u.jp _ hq)]
  exact ((row_data h u).ps _ hq _ hv).trans_eq (by ring)

end Ptwo.Early
