import Ptwo.EarlyData

/-! Both close-pair coordinates in a cell can be priced at the same
point. Use the full primitive only after retaining the mixed subtraction. -/
noncomputable section
open Finset MeasureTheory
namespace Ptwo.Early
open Gram Pack

def compare (j : ℝ → ℝ) (z d x y : ℝ) :=
  j (z-x^2-d-y^2)/(j (z-x^2)+d)

def excess (j : ℝ → ℝ) (z d : ℝ) (x : ℝ) :=
  (moment j z + 1.5*d)/j z - moment j (z-x^2-d)/(j (z-x^2)+d)

variable {S Q : Finset ℕ} {g : ℕ → ℝ} {ρ : ℝ → ℝ} {b t z d pmin : ℝ}
  {q v : ℕ} {x y : ℝ}
variable (h : Dickman ρ) (u : Input S Q g (cumulative ρ) b t z d pmin)
include h u

lemma compare_basic (x y : ℝ) :
    compare (cumulative ρ) z d x y ≤ cumulative ρ (z-y^2)/cumulative ρ z := by
  have hh := add_pos_of_nonneg_of_pos (CellMass.j_nonneg h.profile (z-x^2)) u.dp
  rw [compare,div_le_div_iff₀ hh (jpos u)]
  apply le_trans _ (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right u.dp.le)
    (CellMass.j_nonneg h.profile (z-y^2)))
  apply le_trans _ ((h.pair (sq_nonneg x) (sq_nonneg y) z).trans_eq (mul_comm _ _))
  exact mul_le_mul_of_nonneg_right (h.jmono (by linarith only [u.dp])) (jpos u).le

lemma compare_inside (hq : q ∈ Q) (hx : x ∈ Set.Icc (leftRoot t q) (rightRoot t q))
    (hv : v ∈ Q) (hy : y ∈ Set.Icc (leftRoot t v) (rightRoot t v)) :
    compare (cumulative ρ) z d x y ≤ lower (cumulative ρ) b t z q v / J S g q := by
  have h₁ := (rootbounds u hq hx).2.2.2.2
  have h₂ := (rootbounds u hv hy).2.2.2.2
  have hc := CellMass.j_nonneg h.profile (z-x^2-d-y^2)
  have hu := add_pos_of_nonneg_of_pos (CellMass.j_nonneg h.profile (z-x^2)) u.dp
  rw [compare,div_le_div_iff₀ hu (u.jp _ hq),lower]
  apply (mul_le_mul_of_nonneg_left (u.up q hq x hx) hc).trans
  rw [← mul_assoc, mul_comm _ b]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (h.jmono (by linarith only [h₁,h₂])) u.bp.le) hu.le

lemma packed (hq : q ∈ Q) (hx : x ∈ Set.Icc (leftRoot t q) (rightRoot t q))
    {w : ℝ → ℝ} (hc : Continuous w)
    (h₁ : ∀ y, cumulative ρ (z-y^2)/cumulative ρ z ≤ w y)
    (h₂ : ∀ v ∈ Q, ∀ y ∈ Set.Icc (leftRoot t v) (rightRoot t v), J S g v / G S g ≤ w y) :
    (∑ v ∈ Q, (1/G S g*J S g v-lower (cumulative ρ) b t z q v / J S g q)*rightRoot t v/v)
      ≤ 2*(∫ y in (1/4:ℝ)..1, w y) -
          moment (cumulative ρ) (z-x^2-d)/(cumulative ρ (z-x^2)+d) := by
  have hC : Continuous (compare (cumulative ρ) z d x) :=
    (Moment.cont_integrand h.profile _).div_const _
  let f (y : ℝ) := 2*(w y - compare (cumulative ρ) z d x y)
  have hf : Continuous f := continuous_const.mul (hc.sub hC)
  apply le_trans (b:=∫ y in (1/4:ℝ)..1, f y)
  · apply Pack.integral u.cell (hf.intervalIntegrable _ _)
    · intro y _
      exact mul_nonneg zero_le_two (sub_nonneg.mpr ((compare_basic h u x y).trans (h₁ y)))
    intro v hv y hy
    have hb := sub_le_sub (h₂ v hv y hy) (compare_inside h u hq hx hv hy)
    rw [show J S g v / G S g = 1/G S g*J S g v by ring] at hb
    have hn := row_nn h u hq hv
    have hl := sub_nonneg.mpr (u.cell.lr v hv)
    rw [mul_div_assoc]
    apply (mul_le_mul_of_nonneg_left (root_width u.tp (u.data.prime _ hv)) hn).trans
    exact (mul_le_mul_of_nonneg_right hb (mul_nonneg zero_le_two hl)).trans_eq
      (by unfold f; ring)
  · apply le_of_eq
    unfold f moment
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub (hc.intervalIntegrable _ _) (hC.intervalIntegrable _ _)]
    unfold compare
    simp only [div_eq_mul_inv, intervalIntegral.integral_mul_const]
    ring

lemma load_le (hq : q ∈ Q) (hx : x ∈ Set.Icc (leftRoot t q) (rightRoot t q)) :
    nload S Q g (cumulative ρ) b t z q ≤ eta (cumulative ρ) z d pmin x := by
  let j := cumulative ρ
  let m := ∑ v ∈ Q, (1/G S g*J S g v-lower j b t z q v / J S g q)*rightRoot t v/v
  have hl : 0 ≤ m := by
    exact sum_nonneg fun v hv => div_nonneg (mul_nonneg (row_nn h u hq hv)
      (root_pos' u.tp (u.data.prime _ hv)).le) (Nat.cast_nonneg _)
  have h₁ : m ≤ 1.5 - moment j (z-x^2-d)/(j (z-x^2)+d) := by
    have hh := packed h u hq hx (w:= fun _ => 1) continuous_const
      (fun _ => (div_le_one (jpos u)).mpr (h.jmono (sub_le_self _ (sq_nonneg _))))
      (fun v hv _ _ => (div_le_one (G_pos u.data)).mpr (u.cap _ hv))
    rw [intervalIntegral.integral_const,smul_eq_mul,show (2:ℝ)*((1-1/4)*1)=1.5 by norm_num] at hh
    exact hh
  have h₂ : m ≤ (moment j z + 1.5*d)/j z - moment j (z-x^2-d)/(j (z-x^2)+d) := by
    have hh := packed h u hq hx (w:=fun y => (cumulative ρ (z-y^2)+d)/cumulative ρ z)
      (((Moment.cont_integrand h.profile _).add continuous_const).div_const _)
      (fun _ => div_le_div_of_nonneg_right (le_add_of_nonneg_right u.dp.le) (jpos u).le)
      (fun v hv _ hy => (ratio_le u hv hy).trans (min_le_right _ _))
    apply hh.trans_eq
    congr 1
    unfold moment j
    simp only [div_eq_mul_inv,intervalIntegral.integral_mul_const]
    rw [intervalIntegral.integral_add ((Moment.cont_integrand h.profile _).intervalIntegrable _ _)
      intervalIntegrable_const,intervalIntegral.integral_const,smul_eq_mul]
    ring
  have hn : m ≤ min 1.5 ((moment j z + 1.5*d)/j z) - moment j (z-x^2-d)/(j (z-x^2)+d) := by
    rw [← min_sub_sub_right]
    exact le_min h₁ h₂
  unfold nload Row.load eta
  apply add_le_add
  · have he : 1/G S g*J S g q ≤ 1 := by
      rw [one_div,inv_mul_eq_div]
      exact (div_le_one (G_pos u.data)).mpr (u.cap _ hq)
    exact div_le_div₀ zero_le_one he u.pp (u.minp _ hq)
  · have hp : 0 < x := (root_pos u.tp _).trans_le hx.1
    exact div_le_div₀ (hl.trans hn) hn hp hx.2

end Ptwo.Early
