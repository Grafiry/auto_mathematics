import Ptwo.Cells
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Packing disjoint real intervals. Prices may be tested against an
integrable function or a finite collection of closed, overlapping panels. -/
noncomputable section
open Finset MeasureTheory
namespace Ptwo.Pack

structure Cells (Q : Finset ℕ) (l r : ℕ → ℝ) (a b : ℝ) : Prop where
  ab : a ≤ b
  lo : ∀ q ∈ Q, a ≤ l q
  hi : ∀ q ∈ Q, r q ≤ b
  lr : ∀ q ∈ Q, l q ≤ r q
  sep : ∀ q ∈ Q, ∀ v ∈ Q, q < v → r q ≤ l v

variable {Q : Finset ℕ} {l r : ℕ → ℝ} {a b : ℝ}

theorem primitive (hc : Cells Q l r a b) {f : ℝ → ℝ} {g : ℕ → ℝ}
    (hm : MonotoneOn f (Set.Icc a b))
    (hg : ∀ i ∈ Q, g i ≤ f (r i) - f (l i)) :
    ∑ i ∈ Q, g i ≤ f b - f a := by
  induction Q using Finset.induction_on_max generalizing b with
  | empty =>
    rw [sum_empty,sub_nonneg]
    exact hm (Set.left_mem_Icc.mpr hc.ab) (Set.right_mem_Icc.mpr hc.ab) hc.ab
  | insert i A hi ih =>
    have hni : i ∉ A := fun h => (hi _ h).false
    have hi' := mem_insert_self i A
    have hs : A ⊆ insert i A := subset_insert _ _
    have hc' : Cells A l r a (l i) := {
      ab := hc.lo _ hi'
      lo := fun _ h => hc.lo _ (hs h)
      hi := fun x h => hc.sep x (hs h) _ hi' (hi x h)
      lr := fun _ h => hc.lr _ (hs h)
      sep := fun _ h _ h' => hc.sep _ (hs h) _ (hs h') }
    have hh := hc.hi i hi'
    have hu := hc.lr i hi'
    have ha := ih hc' (hm.mono (Set.Icc_subset_Icc le_rfl (hu.trans hh))) (fun x hx => hg x (hs hx))
    have he := hm (Set.mem_Icc.mpr ⟨hc'.ab.trans hu,hh⟩) (Set.right_mem_Icc.mpr hc.ab) hh
    rw [sum_insert hni]
    linarith only [hg i hi',ha,he]

lemma sub_int {f : ℝ → ℝ} (hab : a ≤ b) (hf : IntervalIntegrable f volume a b)
    {x y : ℝ} (hx : x ∈ Set.Icc a b) (hy : y ∈ Set.Icc a b) :
    IntervalIntegrable f volume x y :=
  hf.mono_set (Set.uIcc_subset_uIcc (by rwa [Set.uIcc_of_le hab]) (by rwa [Set.uIcc_of_le hab]))

theorem integral (hc : Cells Q l r a b) {f : ℝ → ℝ} {g : ℕ → ℝ}
    (hf : IntervalIntegrable f volume a b) (hn : ∀ x ∈ Set.Icc a b, 0 ≤ f x)
    (hg : ∀ i ∈ Q, ∀ x ∈ Set.Icc (l i) (r i), g i ≤ (r i - l i) * f x) :
    ∑ i ∈ Q, g i ≤ ∫ x in a..b, f x := by
  let F := fun x => ∫ t in a..x, f t
  have hid {x y : ℝ} (hx : x ∈ Set.Icc a b) (hy : y ∈ Set.Icc a b) :
      F y - F x = ∫ t in x..y, f t := by
    rw [sub_eq_iff_eq_add',eq_comm]
    exact intervalIntegral.integral_add_adjacent_intervals
      (sub_int hc.ab hf (Set.left_mem_Icc.mpr hc.ab) hx) (sub_int hc.ab hf hx hy)
  have hM : MonotoneOn F (Set.Icc a b) := by
    intro x hx y hy hxy
    rw [← sub_nonneg,hid hx hy]
    exact intervalIntegral.integral_nonneg hxy (fun u hu =>
      hn _ ⟨hx.1.trans hu.1,hu.2.trans hy.2⟩)
  have hF : F a = 0 := by simp [F]
  refine (primitive hc hM ?_).trans_eq (by rw [hF,sub_zero])
  intro i hi
  have h₁ := hc.lo _ hi
  have h₂ := hc.hi _ hi
  have h₃ := hc.lr _ hi
  have hl : l i ∈ Set.Icc a b := ⟨h₁,h₃.trans h₂⟩
  have hr : r i ∈ Set.Icc a b := ⟨h₁.trans h₃,h₂⟩
  rw [hid hl hr]
  rcases h₃.eq_or_lt with he|he
  · have ht := hg i hi (l i) (Set.left_mem_Icc.mpr h₃)
    rw [he, sub_self, zero_mul] at ht
    simpa [he] using ht
  have hp := sub_pos.mpr he
  have hh : ∀ x ∈ Set.Icc (l i) (r i), g i/(r i-l i) ≤ f x :=
    fun x hx => (div_le_iff₀' hp).mpr (hg i hi x hx)
  have hh' := intervalIntegral.integral_mono_on h₃
    (f := fun _ => g i/(r i-l i)) intervalIntegrable_const (sub_int hc.ab hf hl hr) hh
  rwa [intervalIntegral.integral_const,smul_eq_mul,mul_div_cancel₀ _ hp.ne'] at hh'

def charge (I : Finset ℕ) (l r B : ℕ → ℝ) (x : ℝ) :=
  ∑ i ∈ I, (Set.Icc (l i) (r i)).indicator (fun _ => B i) x

theorem panels (hc : Cells Q l r a b) {I : Finset ℕ} {L R B g : ℕ → ℝ}
    (hl : ∀ j ∈ I, L j ≤ R j) (hb : ∀ j ∈ I, 0 ≤ B j)
    (hg : ∀ q ∈ Q, ∀ x ∈ Set.Icc (l q) (r q),
      ∃ j ∈ I, x ∈ Set.Icc (L j) (R j) ∧ g q ≤ (r q-l q)*B j) :
    ∑ q ∈ Q, g q ≤ ∑ j ∈ I, (R j-L j)*B j := by
  let f (j : ℕ) := (Set.Icc (L j) (R j)).indicator (fun _ => B j)
  have hn : ∀ j ∈ I, ∀ x, 0 ≤ f j x :=
    fun j hj _ => Set.indicator_nonneg (fun _ _ => hb _ hj) _
  have hf : ∀ j ∈ I, Integrable (f j) :=
    fun _ _ => (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const (by rw [Real.volume_Icc]; simp))
  have hh : Integrable (charge I L R B) := integrable_finsetSum I hf
  have hp : ∀ x, 0 ≤ charge I L R B x :=
    fun x => sum_nonneg (fun j hj => hn j hj x)
  apply (integral hc hh.intervalIntegrable (fun x _ => hp x) ?_).trans
  · rw [intervalIntegral.integral_of_le hc.ab]
    apply (setIntegral_le_integral hh (ae_of_all _ hp)).trans_eq
    rw [show charge I L R B = fun x => ∑ i ∈ I, f i x from rfl,integral_finsetSum I hf]
    apply sum_congr rfl
    intro j hj
    unfold f
    rw [integral_indicator_const (B j) measurableSet_Icc,Real.volume_real_Icc,
      max_eq_left (sub_nonneg.mpr (hl j hj)),smul_eq_mul]
  · intro q hq x hx
    obtain ⟨j,hj,hx',he⟩ := hg q hq x hx
    apply he.trans
    apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr (hc.lr q hq))
    have hh' := single_le_sum (s:=I) (f:=fun i => f i x) (fun i hi => hn i hi x) hj
    rw [show f j x = B j by unfold f; rw [Set.indicator_of_mem hx']] at hh'
    exact hh'

end Ptwo.Pack
