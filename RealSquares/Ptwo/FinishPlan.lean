import Ptwo.FinishCover
import Ptwo.FinishIncome
import Ptwo.Charge

/-! Assemble a single charge plan using the same cutoff in all four
families. The half-open prime ranges are disjoint and exhaustive. -/
noncomputable section
open Finset Real
open scoped BigOperators
namespace Ptwo.Finish

structure Family where
  D : ℕ → Finset ℕ
  y : ℕ → ℕ → ℝ

def Family.sum (F : Family) (x : ℝ) (A : Finset ℕ) :=
  ∑ p ∈ A, cost x p (F.D p) (F.y p)

def splice (x Z : ℝ) {α : Type*} (a b c : ℕ → α) (p : ℕ) : α :=
  if (p:ℝ) < Z then a p else if (p:ℝ) < Repeat.cutoff x then b p else c p

def merge (x Z : ℝ) (a b c : Family) : Family :=
  ⟨splice x Z a.D b.D c.D, splice x Z a.y b.y c.y⟩

def plan (x Z : ℝ) (a b c : Family) : Charge.Plan where
  marks := below (x+1)
  repeats := Repeat.marks x Z
  small := fun p ↦ (p:ℝ) < Z
  S := (merge x Z a b c).D
  y := (merge x Z a b c).y
  V := fun _ ↦ Repeat.support x Z
  z := Repeat.vector x Z

structure Admissible (x Z : ℝ) (a b c : Family) : Prop where
  small : SmallMarks.Strategy x Z a.D a.y
  early : ∀ p ∈ Repeat.marks x Z, High.Permit x Z p (b.D p) (b.y p)
  high : ∀ p ∈ below (x+1) \ below (Repeat.cutoff x), High.Permit x Z p (c.D p) (c.y p)

variable {x Z : ℝ} {p : ℕ} {a b c : Family} {r : Row}

lemma cut_le (hv : Early.Valid r.run x Z) : Repeat.cutoff x ≤ x+1 := by
  have he : Real.exp (L x) = x+1 := Real.exp_log (by linarith [hv.hx] : 0 < x+1)
  exact (Real.exp_le_exp.mpr (by linarith [hv.hl] : 0.35*L x ≤ L x)).trans_eq he

lemma le_cutoff (hv : Early.Valid r.run x Z) : 37 ≤ Z :=
  le_trans (by exact_mod_cast hv.pmin) hv.Zmin

lemma exp_endpoint (hv : Early.Valid r.run x Z) : Real.exp (L x) = x+1 :=
  Real.exp_log (by linarith [hv.hx] : 0 < x+1)

lemma Admissible.small_permit (h : Admissible x Z a b c) (hp : p.Prime)
    (hs : (p:ℝ) < Z) :
    SmallMarks.Permit x p ((merge x Z a b c).D p) ((merge x Z a b c).y p) := by
  have hm := mem_below.mpr ⟨hs,hp⟩
  simp only [merge,splice,ite_eq_left hs]
  exact ⟨h.small.support p hm,h.small.nonneg p hm,h.small.head p hm⟩

lemma Admissible.other_permit (h : Admissible x Z a b c) (hp : p.Prime)
    (hu : (p:ℝ) < x+1) (hs : ¬(p:ℝ) < Z) :
    High.Permit x Z p ((merge x Z a b c).D p) ((merge x Z a b c).y p) := by
  simp only [merge,splice,ite_eq_right hs]
  by_cases hl : (p:ℝ) < Repeat.cutoff x
  · rw [ite_eq_left hl,ite_eq_left hl]
    exact h.early p (Repeat.mem_marks.mpr ⟨hp,not_lt.mp hs,hl⟩)
  · rw [ite_eq_right hl,ite_eq_right hl]
    exact h.high p (mem_sdiff.mpr ⟨mem_below.mpr ⟨hu,hp⟩,
      fun hn ↦ hl (mem_below.mp hn).1⟩)

theorem plan_valid (hv : Early.Valid r.run x Z) (h : Admissible x Z a b c) :
    Charge.Valid (L x) (Repeat.cutoff x) (plan x Z a b c) := by
  have hz : 23 ≤ Z := by linarith [le_cutoff hv]
  have hsquare : ∀ p : ℕ, p.Prime → (p:ℝ) < Repeat.cutoff x →
      ¬(p:ℝ) < Z → p ∈ Repeat.marks x Z :=
    fun _ hp hu hs ↦ Repeat.mem_marks.mpr ⟨hp,not_lt.mp hs,hu⟩
  have hn : ∀ p : ℕ, p.Prime → (p:ℝ) < Real.exp (L x) → ¬ (p:ℝ) < Z →
      High.Permit x Z p ((merge x Z a b c).D p) ((merge x Z a b c).y p) :=
    fun _ hp hu hs ↦ h.other_permit hp (hu.trans_eq (exp_endpoint hv)) hs
  refine ⟨(Repeat.cutoff_range hv.hl).1,(Repeat.cutoff_range hv.hl).2,
    fun q p _ _ hqp hs ↦ (Nat.cast_lt.mpr hqp).trans hs,
    fun _ hp hu ↦ mem_below.mpr ⟨hu.trans_eq (exp_endpoint hv),hp⟩,?_,?_,?_,?_,?_,
    hsquare,?_,?_⟩
  · intro p hp hu
    by_cases hs : (p:ℝ) < Z
    · exact (h.small_permit hp hs).support
    · exact (hn p hp hu hs).support
  · intro p hp hu
    by_cases hs : (p:ℝ) < Z
    · exact (h.small_permit hp hs).nonneg
    · exact (hn p hp hu hs).nonneg
  · intro p hp _ hs
    exact (h.small_permit hp hs).head.symm.le
  · intro p hp hu hs
    exact (hn p hp hu hs).head
  · intro p hp hu hs q hq hq' hd
    exact (hn p hp hu hs).single q hq (not_lt.mp hq') hd
  · intro p hp hu hs d hd
    have hsup := Repeat.support_valid hz (hsquare p hp hu hs) hd
    exact ⟨hsup.1,hsup.2.2⟩
  · intro p _ _ _
    exact (Repeat.vector_base x hz p).symm.le

lemma merge_sum (hv : Early.Valid r.run x Z) (a b c : Family) :
    (merge x Z a b c).sum x (below (x+1)) =
      a.sum x (below Z) + b.sum x (Repeat.marks x Z) +
        c.sum x (below (x+1) \ below (Repeat.cutoff x)) := by
  let M := merge x Z a b c
  have ha : M.sum x (below Z) = a.sum x (below Z) := by
    apply sum_congr rfl
    intro p hp
    simp only [M,merge,splice,ite_eq_left (mem_below.mp hp).1]
  have hb : M.sum x (Repeat.marks x Z) = b.sum x (Repeat.marks x Z) := by
    apply sum_congr rfl
    intro p hp
    obtain ⟨_,hl,hu⟩ := Repeat.mem_marks.mp hp
    simp only [M,merge,splice,ite_eq_right (not_lt.mpr hl),ite_eq_left hu]
  have hc : M.sum x (below (x+1) \ below (Repeat.cutoff x)) =
      c.sum x (below (x+1) \ below (Repeat.cutoff x)) := by
    apply sum_congr rfl
    intro p hp
    obtain ⟨hp,hn⟩ := mem_sdiff.mp hp
    have hlt : ¬ (p:ℝ) < Repeat.cutoff x :=
      fun h ↦ hn (mem_below.mpr ⟨h,(mem_below.mp hp).2⟩)
    have hZ : ¬ (p:ℝ) < Z := fun h ↦ hlt (h.trans_le hv.rangeZ)
    simp only [M,merge,splice,ite_eq_right hlt,ite_eq_right hZ]
  rw [← ha,← hb,← hc]
  unfold Family.sum Repeat.marks
  rw [add_comm (∑ p ∈ below Z, _),sum_sdiff (below_mono hv.rangeZ),
    add_comm (∑ p ∈ below (Repeat.cutoff x), _), sum_sdiff (below_mono (cut_le hv))]

theorem reach_target (hv : Early.Valid r.run x Z) (h : Admissible x Z a b c)
    (hs : a.sum x (below Z) ≤ L x*(1-V Z)+(r.extra:ℝ)/1000000)
    (hm : b.sum x (Repeat.marks x Z) ≤ L x*V Z - Early.reserve r.run + Early.paid r.run)
    (hh : c.sum x (below (x+1) \ below (Repeat.cutoff x)) ≤ (r.cap:ℝ)/1000000)
    (hex : Exact r) (hb : budget r = true) :
    H x / (210*L x) < ((hits x).card:ℝ) := by
  have hv' := plan_valid hv h
  have hz : 23 ≤ Z := by linarith [le_cutoff hv]
  have hr := Repeat.total_bound hv.hx hv.hl hz
  have ht := Repeat.tail_bound hv.hx hv.hl
  have hpaid := budget_real hv hex hb
  apply Charge.quantitative_of_total massBound hv.hx (by linarith [hv.hl])
    le_rfl (by linarith) hv'
  change 0.005 < L x - ((merge x Z a b c).sum x (below (x+1)) +
    (∑ p ∈ Repeat.marks x Z, cost x (p^2) (Repeat.support x Z) (Repeat.vector x Z p)) +
    Charge.tail x (L x) (Repeat.cutoff x))
  rw [merge_sum hv]
  linarith only [hs,hm,hh,hr,ht,hpaid]

end Ptwo.Finish
