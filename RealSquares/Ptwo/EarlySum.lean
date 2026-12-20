import Ptwo.EarlySumMain

/-!
# Final summation for the earlier marked primes

A nonnegative correction is charged to the log of the whole prime
cell. The code's trapezoid weight bounds the log of the numerical
panel. The single test on the complete integer sum excludes the
failure sentinel in every summand.
-/

noncomputable section
open Real Finset
namespace Ptwo.Early
open Calc Fixed

variable {v : Run} {x Z : ℝ} {p i : ℕ} (h : Valid v x Z)
include h

theorem outer_node_pos (i : ℕ) : 0 < outer v i := by
  have ha := h.apos
  have h₁ : 0 < v.a := value_lt.mp (by rwa [value_zero] : value 0 < value v.a)
  exact h₁.trans_le (Nat.le_add_right _ _)

theorem outer_bill_eq (hi : i < v.n) :
    bill v i = mulU (weight (outer v i) (outer v (i+1))) (outerDisc v i) := by
  have ht := (below_sumN (f:=bill v) hi).trans_lt h.test
  unfold bill rate at ht ⊢
  dsimp only at ht ⊢
  split at ht
  · rename_i he
    rw [ite_eq_left he]
    rfl
  · exact (lt_irrefl _ ht).elim

theorem outer_log_price :
    (∑ i ∈ range v.n, (log (value (outer v (i+1))) - log (value (outer v i))) *
      value (outerDisc v i)) ≤ paid v := by
  rw [paid, rangeEq, value_sum]
  refine sum_le_sum fun i hi => ?_
  rw [outer_bill_eq h (mem_range.mp hi)]
  have hle : outer v i ≤ outer v (i+1) := node_mono _ _ _ (Nat.le_succ _)
  exact (mul_le_mul_of_nonneg_right (log_weight (outer_node_pos h i) hle)
    (nonneg (outerDisc v i))).trans (le_mulU _ _)

theorem outer_range (hr : Rosser23) (ha : AxlerProduct) : value v.a ≤ value (endPt v) :=
  h.lo.trans ((div_le_div_of_nonneg_right (T_mono h.rangeZ) h.hlpos.le).trans (h.end_le hr ha))

theorem log_cells (hr : Rosser23) (ha : AxlerProduct) :
    Pack.Cells (Repeat.marks x Z)
      (fun p => log (Pack.l (L x) p)) (fun p => log (Pack.r (L x) p))
      (log (value v.a)) (log (value (endPt v))) := by
  have hc := Pack.primeCells h.hlpos (outer_range h hr ha)
    (Q:=Repeat.marks x Z) (fun _ hp => (Repeat.mem_marks.mp hp).1)
    (fun _ hp => h.prime_start hp) (fun _ hp => h.prime_top hp hr ha)
  exact ⟨log_le_log h.apos hc.ab, fun _ hp => log_le_log h.apos (hc.lo _ hp),
    fun p hp => log_le_log (Pack.rpos h.hlpos (Repeat.mem_marks.mp hp).1) (hc.hi p hp),
    fun p hp => log_le_log (Pack.lpos h.hlpos p) (hc.lr p hp),
    fun p hp q hq hlt => log_le_log (Pack.rpos h.hlpos (Repeat.mem_marks.mp hp).1)
      (hc.sep p hp q hq hlt)⟩

theorem correction_bound (hr : Rosser23) (ha : AxlerProduct) (d : ℕ → ℝ)
    (hn : ∀ p ∈ Repeat.marks x Z, 0 ≤ d p)
    (hd : ∀ p ∈ Repeat.marks x Z, ∀ s : ℝ, ∀ i < v.n,
      Touch v x p (outer v i) (outer v (i+1)) s → d p ≤ value (outerDisc v i)) :
    (∑ p ∈ Repeat.marks x Z, d p/p) ≤ paid v := by
  refine le_trans ?_ (outer_log_price h)
  refine Pack.panels (log_cells h hr ha) (I:=range v.n)
    (L:=fun i => log (value (outer v i))) (R:=fun i => log (value (outer v (i+1))))
    (B:=fun i => value (outerDisc v i)) ?_ (fun _ _ => nonneg _) ?_
  · exact fun i _ => log_le_log (pos (outer_node_pos h i))
      (mono (node_mono _ _ _ (Nat.le_succ _)))
  · intro p hp t ht
    have hpr := (Repeat.mem_marks.mp hp).1
    have h₁ : Pack.l (L x) p ≤ exp t := (log_le_iff_le_exp (Pack.lpos h.hlpos p)).mp ht.1
    have h₂ : exp t ≤ Pack.r (L x) p := (le_log_iff_exp_le (Pack.rpos h.hlpos hpr)).mp ht.2
    obtain ⟨i,hi,hlo,hhi⟩ := cover h.n ((h.prime_start hp).trans h₁)
      (h₂.trans (h.prime_top hp hr ha))
    have htouch : Touch v x p (outer v i) (outer v (i+1)) (exp t) := ⟨⟨h₁,h₂⟩,hlo,hhi⟩
    have ht₁ := (log_le_iff_le_exp (pos (outer_node_pos h i))).mpr hlo
    have ht₂ := (le_log_iff_exp_le (pos (outer_node_pos h (i+1)))).mpr hhi
    refine ⟨i,mem_range.mpr hi,⟨ht₁,ht₂⟩,?_⟩
    rw [div_eq_mul_one_div,mul_comm]
    exact mul_le_mul (log_cell_lower hpr h.hlpos) (hd _ hp _ i hi htouch)
      (hn p hp) (sub_nonneg.mpr (ht.1.trans ht.2))

theorem summary (hr : Rosser23) (ha : AxlerProduct) (C d : ℕ → ℝ)
    (hn : ∀ p ∈ Repeat.marks x Z, 0 ≤ d p)
    (hc : ∀ p ∈ Repeat.marks x Z, C p ≤ eg⁻¹ * (1/Pack.l (L x) p - 1)/p + d p/p)
    (hd : ∀ p ∈ Repeat.marks x Z, ∀ s : ℝ, ∀ i < v.n,
      Touch v x p (outer v i) (outer v (i+1)) s → d p ≤ value (outerDisc v i)) :
    (∑ p ∈ Repeat.marks x Z, C p) ≤ L x * V Z - reserve v + paid v := by
  refine (sum_le_sum hc).trans ?_
  rw [sum_add_distrib]
  exact add_le_add (main_bound h hr ha) (correction_bound h hr ha d hn hd)

end Ptwo.Early
