import Ptwo.FullPriceCharge

/-! Exact coverage of the numerical grid, including both endpoints. -/

noncomputable section
open Real Finset Ptwo.Fixed
namespace Ptwo.FullPrice

structure Checked (R : Rect) (m : ℕ) : Prop where
  mpos : 0 < m
  lpos : 0 < R.lo
  order : R.lo ≤ R.hi
  hi : R.hi ≤ S
  good : ∀ i < m, validCell R m i = true

variable {R : Rect} {m i : ℕ} {x : ℝ}

theorem checked_of (ok : check R m = true) : Checked R m := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range] at ok
  exact ⟨ok.1.1.1.1,ok.1.1.1.2,ok.1.1.2,ok.1.2,ok.2⟩

theorem node_mono (R : Rect) (m : ℕ) : Monotone (node R m) := by
  intro i j h
  exact Nat.add_le_add_left (Nat.div_le_div_right (Nat.mul_le_mul_left _ h)) _

private theorem chain (a : ℕ → ℝ) (hm : 0 < m) (hl : a 0 ≤ x) (hu : x ≤ a m) :
    ∃ i < m, a i ≤ x ∧ x ≤ a (i+1) := by
  induction m with
  | zero => omega
  | succ m ih =>
    rcases le_or_gt (a m) x with h|h
    · exact ⟨m, Nat.lt_succ_self m,h,hu⟩
    have hm' : 0 < m := by
      by_contra! he
      have hz : m = 0 := by omega
      rw [hz] at h
      exact h.not_ge hl
    obtain ⟨i,hi,h₁,h₂⟩ := ih hm' h.le
    exact ⟨i,Nat.lt_succ_of_lt hi,h₁,h₂⟩

namespace Checked
variable (hc : Checked R m)
include hc

omit hc in
theorem first : node R m 0 = R.lo := by simp [node]
theorem last : node R m m = R.hi := by
  rw [node, Nat.mul_div_cancel _ hc.mpos,Nat.add_sub_of_le hc.order]

theorem cover (hlo : value R.lo ≤ x) (hhi : x ≤ value R.hi) :
    ∃ i < m, value (node R m i) ≤ x ∧ x ≤ value (node R m (i+1)) := by
  exact chain (fun i => value (node R m i)) hc.mpos
    (by rw [first]; exact hlo) (by rw [hc.last]; exact hhi)

theorem bin (hi : i < m) : Bin R (node R m i) (node R m (i+1)) := by
  have h := hc.good i hi
  simp only [validCell,Bool.and_eq_true,decide_eq_true_eq] at h
  have hl := (node_mono R m (Nat.zero_le i))
  rw [first] at hl
  exact ⟨hc.lpos,hc.order.trans hc.hi,hc.lpos.trans_le hl,
    node_mono R m (Nat.le_succ _),h.1,h.2⟩
end Checked

theorem correction_bound (R : Rect) (m : ℕ) :
    ∑ i ∈ range m, (value (node R m (i+1)) - value (node R m i)) *
        value (density R (node R m i) (node R m (i+1))) ≤ value (correction R m) := by
  have he : correction R m = ∑ i ∈ range m, priceCell R m i := by
    rw [correction,← List.sum_toFinset _ (List.nodup_range (n:=m))]
    rw [show (List.range m).toFinset = range m by ext i; simp]
  rw [he,Full.Table.value_sum]
  refine sum_le_sum fun i _ => ?_
  rw [← value_sub (node_mono R m (Nat.le_succ i))]
  exact le_mulU _ _

namespace Model
variable (s : Model)

theorem extra_total (hc : Checked s.R m) :
    ∑ q ∈ s.Q, s.extra q/q ≤ value (correction s.R m) := by
  have h₀ := s.cells (a:=value s.R.lo) (b:=value s.R.hi)
    le_rfl le_rfl (mono hc.order)
  refine le_trans ?_ (correction_bound s.R m)
  refine Pack.panels h₀ (I:=range m) (L:=fun i => value (node s.R m i))
    (R:=fun i => value (node s.R m (i+1)))
    (B:=fun i => value (density s.R (node s.R m i) (node s.R m (i+1))))
    (fun i _ => mono (node_mono _ _ (Nat.le_succ i))) (fun _ _ => nonneg _) ?_
  intro q hq x hx
  obtain ⟨i,hi,hl,hr⟩ := hc.cover ((s.lo_left hq).trans hx.1) (hx.2.trans (s.h_hi hq))
  exact ⟨i,mem_range.mpr hi,⟨hl,hr⟩,s.extra_charge (hc.bin hi) hq hx hl hr⟩

theorem eta_ok (hc : Checked s.R m) {q : ℕ} (hq : q ∈ s.Q) : s.load q < 1 := by
  have hl : s.left q ≤ s.h q := Pack.root_span s.sigma_pos (s.prime hq)
  obtain ⟨i,hi,h₁,h₂⟩ := hc.cover ((s.lo_left hq).trans hl) (s.h_hi hq)
  exact s.load_lt (hc.bin hi) hq ⟨hl,le_rfl⟩ h₁ h₂

theorem priced (hc : Checked s.R m) :
    High.Priced s.Z s.r s.y s.k s.c (s.y/s.sigma + value (correction s.R m)) := by
  obtain ⟨w,hw,he⟩ := Row.estimate s.row_data (h:=s.h) (eta:=s.load)
    (sqrt_nonneg s.y) (fun _ h => s.h_pos h) (fun _ h => s.eta_ok hc h) (fun _ _ => le_rfl)
  rw [sq_sqrt s.y0, mul_one_div] at he
  exact ⟨w,hw,he.trans (add_le_add le_rfl (s.extra_total hc))⟩

end Model
end Ptwo.FullPrice
