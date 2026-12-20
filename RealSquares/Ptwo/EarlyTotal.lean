import Ptwo.EarlyPrice

/-! The price is charged against interval length in the variable w².
The row itself was integrated against 2 dw. -/
noncomputable section
open Finset Real
namespace Ptwo.Early
open Gram Pack Fixed Calc

structure RowModel (s : Strip) (m : ℕ) (S' Q : Finset ℕ) (g : ℕ → ℝ)
    (ρ : ℝ → ℝ) (t z A : ℝ) : Prop where
  input : Input S' Q g (cumulative ρ) (beta*t) t z (value s.d) s.pmin
  fit : Fit s z
  first : ∀ q ∈ Q, value s.x0 ≤ leftRoot t q
  head : sqrt t * value s.alpha ≤ A
  three : 3 ≤ s.pmin
  mpos : 0 < m
  ok : innerSum s m < fail

namespace RowModel
variable {s : Strip} {m : ℕ} {S' Q : Finset ℕ} {g : ℕ → ℝ}
  {ρ : ℝ → ℝ} {t z A : ℝ} (u : RowModel s m S' Q g ρ t z A)
  {q i : ℕ} (h : Dickman ρ)

def lowerAt (s : Strip) (m i : ℕ) := node s.x0 S m i
def tau (S' Q : Finset ℕ) (g : ℕ → ℝ) (ρ : ℝ → ℝ) (t z : ℝ) :=
  nload S' Q g (cumulative ρ) (beta*t) t z

include u

lemma small (hi : i < m) :
    price s (lowerAt s m i) (lowerAt s m (i+1)) < fail :=
  (below_sumN (f:=inner s m) hi).trans_lt u.ok
omit u in
lemma start_pos (s : Strip) (m i : ℕ) (hs : 0 < s.x0) : 0 < lowerAt s m i :=
  hs.trans_le (Nat.le_add_right _ _)
lemma p3 (hq : q ∈ Q) : 3 ≤ q := by
  have hp : (3:ℝ) ≤ q := (show (3:ℝ) ≤ s.pmin by
    have hu := u.three
    exact_mod_cast (by omega : 3 ≤ s.pmin)).trans (u.input.minp _ hq)
  exact_mod_cast hp

include h
lemma eta_ok (hq : q ∈ Q) : tau S' Q g ρ t z q < 1 := by
  have hp := u.input.data.prime _ hq
  have hl := root_span u.input.tp hp
  obtain ⟨i,hi,h₁,h₂⟩ := cover (a:=s.x0) (b:=S) (x:=rightRoot t q) u.mpos
    ((u.first q hq).trans hl) ((u.input.cell.hi _ hq).trans_eq value_S.symm)
  have hi₀ := start_pos s m i u.fit.good.2.2.2.1
  exact (load_le h u.input hq (Set.right_mem_Icc.mpr hl)).trans_lt
    ((u.fit.eta_bound h hi₀ h₁ h₂).trans_lt (eta_small (u.small hi)))

lemma one_estimate (hr : Rosser23) (ha : AxlerProduct) (hq : q ∈ Q)
    {w : ℝ} (hw : w ∈ Set.Icc (leftRoot t q) (rightRoot t q))
    (hi : i < m) (hx : value (lowerAt s m i) ≤ w) (hy : w ≤ value (lowerAt s m (i+1))) :
    Row.extra A (1/G S' g) (J S' g) (tau S' Q g ρ t z) q ≤
      w^2*(density s (lowerAt s m i) (lowerAt s m (i+1))/(beta*value s.g)) := by
  have hh := (root_pos u.input.tp _).trans_le hw.1
  exact cell_charge h u.input hr ha hq (u.p3 hq) hw u.head (pos (Fit.ratio_pos _ _))
    Fit.top_hi (u.fit.ratio_bound h hx)
    (u.fit.eta_bound h (start_pos _ _ _ u.fit.good.2.2.2.1) hx hy) (eta_small (u.small hi))
    u.fit.gpos (u.fit.g_le h) (nonneg _) (delta_up hh hy)

lemma sum_estimate (hr : Rosser23) (ha : AxlerProduct) :
    (∑ q ∈ Q, Row.extra A (1/G S' g) (J S' g) (tau S' Q g ρ t z) q/q)
      ≤ value (innerSum s m)/(beta*value s.g) := by
  let a := fun i => value (lowerAt s m i)
  let den := beta * value s.g
  have hp : 0 < den := mul_pos beta_pos u.fit.gpos
  have hmono : Monotone a := Fixed.mono.comp (node_mono s.x0 S m)
  have hs : ∀ q ∈ Q, value s.x0^2 ≤ l t q := by
    intro q hq
    have he := pow_le_pow_left₀ (nonneg _) (u.first q hq) 2
    rwa [leftRoot,Real.sq_sqrt (lpos u.input.tp q).le] at he
  have ht : ∀ q ∈ Q, r t q ≤ 1 := by
    intro q hq
    have hu := u.input.cell.hi q hq
    rw [rightRoot, Real.sqrt_le_iff,one_pow] at hu
    exact hu.2
  have hc := primeCells u.input.tp (show value s.x0^2 ≤ 1 from
      pow_le_one₀ (nonneg _) ((Fixed.mono u.fit.good.2.2.2.2).trans_eq value_S))
    u.input.data.prime hs ht
  let B (i : ℕ) := density s (lowerAt s m i) (lowerAt s m (i+1))/den
  have hn (i) (hi : i ∈ range m) : 0 ≤ B i :=
    div_nonneg (density_nonneg (u.small (mem_range.mp hi))) hp.le
  refine le_trans (Pack.panels hc (I:=range m) (L:=fun i => a i ^ 2)
    (R:=fun i => a (i+1)^2) (B:=B)
    (fun i _ => pow_le_pow_left₀ (nonneg _) (hmono (Nat.le_succ _)) 2) hn ?_) ?_
  · intro q hq y hy
    have h₁ := lpos u.input.tp q
    have he := h₁.trans_le hy.1
    have hx : sqrt y ∈ Set.Icc (leftRoot t q) (rightRoot t q) :=
      ⟨sqrt_le_sqrt hy.1,sqrt_le_sqrt hy.2⟩
    obtain ⟨i,hi,hx₁,hx₂⟩ := cover (b:=S) u.mpos ((u.first _ hq).trans hx.1)
      ((hx.2.trans (u.input.cell.hi _ hq)).trans_eq value_S.symm)
    have hv := u.one_estimate h hr ha hq hx hi hx₁ hx₂
    rw [Real.sq_sqrt he.le] at hv
    have hq' := u.input.data.prime q hq
    refine ⟨i, mem_range.mpr hi, ⟨?_,?_⟩,charge_linear t hq' hy.2 (hn _ (mem_range.mpr hi)) hv⟩
    · exact (pow_le_pow_left₀ (nonneg _) hx₁ 2).trans_eq (Real.sq_sqrt he.le)
    · exact (Real.sq_sqrt he.le).symm.trans_le (pow_le_pow_left₀ (Real.sqrt_nonneg _) hx₂ _)
  · rw [innerSum,rangeEq,value_sum,Finset.sum_div]
    apply sum_le_sum
    intro i hi
    rw [show B i = _ from rfl, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (price_le (node_mono _ _ _ (Nat.le_succ i))
      (u.small (mem_range.mp hi))) hp.le

theorem charge (hr : Rosser23) (ha : AxlerProduct) (hA : 0 ≤ A) :
    ∃ y, Feasible S' Q A y ∧ obj S' g y ≤ A^2/G S' g + value (innerSum s m)/(beta*value s.g) := by
  obtain ⟨y,hy,he⟩ := Row.estimate (row_data h u.input) hA
    (h:=rightRoot t) (eta:=tau S' Q g ρ t z)
    (fun q hq => root_pos' u.input.tp (u.input.data.prime q hq))
    (fun _ hq => u.eta_ok h hq) (fun _ _ => le_rfl)
  rw [mul_one_div] at he
  exact ⟨y,hy,he.trans (add_le_add le_rfl (u.sum_estimate h hr ha))⟩
end RowModel
end Ptwo.Early
