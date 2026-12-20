import Ptwo.SmallWideGrid
import Ptwo.Pack

/-! Disjoint intervals in reverse reciprocal coordinates. -/

noncomputable section
open Real Finset Ptwo.Fixed
namespace Ptwo.SmallWide

def primes (Z : ℝ) := (below Z).filter (fun p => 3 ≤ p)

def lc (x : ℝ) (p : ℕ) := -(L x/T p)
def rc (x : ℝ) (p : ℕ) := -(L x/right p)

def node (A i : ℕ) := if i ≤ 256 then grid A i else 136*S

def fee (M A i : ℕ) : ℝ := if i < 256 then value (premium M A i) else 0.0000008

variable {x Z : ℝ} {ρ : ℝ → ℝ} {M A E p i : ℕ}

theorem fee_nn (M A i : ℕ) : 0 ≤ fee M A i := by
  unfold fee
  split
  · exact nonneg _
  · norm_num

theorem width_id (x : ℝ) (p : ℕ) : rc x p - lc x p = width x p := by
  unfold lc rc width
  ring

theorem grid_mono (A : ℕ) : Monotone (grid A) :=
  fun _ _ h => Nat.add_le_add_left (Nat.div_le_div_right (Nat.mul_le_mul_left _ h)) _

private theorem chain (a : ℕ → ℝ) {m : ℕ} (hm : 0 < m) (hl : a 0 ≤ x) (hu : x ≤ a m) :
    ∃ i < m, a i ≤ x ∧ x ≤ a (i+1) := by
  induction m with
  | zero => omega
  | succ m ih =>
    rcases le_or_gt (a m) x with h|h
    · exact ⟨m,Nat.lt_succ_self m,h,hu⟩
    have hm' : 0 < m := by
      by_contra! he
      have hz : m = 0 := by omega
      rw [hz] at h
      exact h.not_ge hl
    obtain ⟨i,hi,h₁,h₂⟩ := ih hm' h.le
    exact ⟨i,Nat.lt_succ_of_lt hi,h₁,h₂⟩

namespace Scene
variable (s : Scene x Z M A E)
include s

theorem start_le : value (start A) ≤ L x/T Z := by
  have ha : 0 < micro A := Nat.mul_pos (lt_of_lt_of_le (by decide) s.alo) (by decide)
  have h := divL_le S ha
  rw [value_S,micro_value] at h
  exact (h.trans (one_div_le_one_div_of_le (div_pos (T_pos _) s.Lpos) s.ht)).trans_eq
    (by rw [one_div, inv_div])

theorem start_cap : start A ≤ 20*S := by
  have ha : 0 < micro A := Nat.mul_pos (lt_of_lt_of_le (by decide) s.alo) (by decide)
  unfold start divL
  rw [Nat.div_le_iff_le_mul ha]
  have h₀ : 500000000 ≤ micro A := Nat.mul_le_mul_right 10000 s.alo
  unfold S
  omega

theorem grid_end : grid A 256 = 20*S := by
  rw [grid,Nat.mul_div_cancel _ (by decide), Nat.add_sub_of_le s.start_cap]

theorem node_pair (hi : i < 257) : node A i ≤ node A (i+1) := by
  rcases lt_or_eq_of_le (show i ≤ 256 by omega) with h|h
  · rw [node,node,ite_eq_left h.le,ite_eq_left (by omega : i+1 ≤ 256)]
    exact grid_mono A (Nat.le_succ _)
  · subst i
    simp only [node,ite_eq_left (show 256 ≤ (256:ℕ) by decide),
      ite_eq_right (show ¬ 256+1 ≤ (256:ℕ) by decide), s.grid_end]
    exact Nat.mul_le_mul_right _ (by decide)

theorem cells : Pack.Cells (primes Z) (lc x) (rc x) (-136) (-value (start A)) := by
  have he : ∀ p ∈ primes Z, p.Prime ∧ (p:ℝ) < Z ∧ 3 ≤ p := by
    intro p hp
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hp
    exact ⟨(mem_below.mp h₁).2,(mem_below.mp h₁).1,h₂⟩
  have hl (p : ℕ) (hp : 3 ≤ p) : L x/T p ≤ 136 := by
    have ht : 1 ≤ T p :=
      (by linarith only [T_three_bounds.1] : (1:ℝ) ≤ T 3).trans
        (T_mono (by exact_mod_cast hp))
    exact (div_le_self s.Lpos.le ht).trans s.Lhi
  constructor
  · have h₁ := mono s.start_cap
    rw [show value (20*S) = 20 by norm_num [value,S]] at h₁
    linarith only [h₁]
  · intro p hp
    exact neg_le_neg (hl p (he p hp).2.2)
  · intro p hp
    obtain ⟨hpp,hpZ,_⟩ := he p hp
    exact neg_le_neg (s.start_le.trans (div_le_div_of_nonneg_left s.Lpos.le
      (CellMass.right_pos hpp) (right_le_T hpp hpZ)))
  · intro p hp
    exact neg_le_neg (div_le_div_of_nonneg_left s.Lpos.le (T_pos _)
      (right_gt (he p hp).1).le)
  · intro p hp q _ hpq
    have hpp := (he p hp).1
    exact neg_le_neg (div_le_div_of_nonneg_left s.Lpos.le (CellMass.right_pos hpp)
      (right_le_T hpp (by exact_mod_cast hpq)))

theorem cell_price (h : Dickman ρ) (hp : p ∈ primes Z)
    {u : ℝ} (hu : u ∈ Set.Icc (lc x p) (rc x p)) :
    ∃ i ∈ range 257, u ∈ Set.Icc (-value (node A (i+1))) (-value (node A i)) ∧
      price (cumulative ρ) x p ≤ (rc x p-lc x p) * fee M A i := by
  have hlo : value (node A 0) ≤ -u := by
    have h' := hu.2.trans (s.cells.hi p hp)
    rw [show node A 0 = start A by simp [node,grid]]
    linarith only [h']
  have hhi : -u ≤ value (node A 257) := by
    have h' := (s.cells.lo p hp).trans hu.1
    rw [show value (node A 257) = 136 by norm_num [node,value,S]]
    linarith only [h']
  obtain ⟨i,hi,hlv,huv⟩ := chain (fun i => value (node A i))
    (by decide : 0 < 257) hlo hhi
  refine ⟨i,mem_range.mpr hi,⟨by linarith only [huv],by linarith only [hlv]⟩,?_⟩
  rw [width_id, price]
  have hwidth := sub_nonneg.mpr (s.cells.lr p hp)
  rw [width_id] at hwidth
  apply mul_le_mul_of_nonneg_left _ hwidth
  have hlow : -u ≤ L x/T p := neg_le.mp hu.1
  rcases lt_or_eq_of_le (show i ≤ 256 by omega) with he|he
  · rw [fee,ite_eq_left he]
    rw [node,ite_eq_left he.le] at hlv
    exact s.price_le h (mem_filter.mp hp).1 he (hlv.trans hlow)
  · subst i
    rw [fee,ite_eq_right (by decide : ¬(256:ℕ) < 256)]
    rw [show value (node A 256) = 20 by
      rw [node,ite_eq_left le_rfl,s.grid_end]; norm_num [value,S]] at hlv
    exact s.tail_price h (hlv.trans hlow)

end Scene
end Ptwo.SmallWide
