import Ptwo.SmallMarksTwo
import Mathlib.Tactic.Choose

/-!
# Summation by consecutive prime cells

For the excess cost, exp(u) ≥ 1 + u turns each summand into a
difference of the endpoint majorant itself. This gives an exact
finite telescoping estimate.
-/

noncomputable section
open Real Finset
namespace Ptwo.SmallMarks

variable {x Z a : ℝ} {p : ℕ}

private theorem cells_nat (g : ℝ → ℝ) {n : ℕ} (hn : 2 ≤ n) :
    ∑ p ∈ below n, (g (right p) - g (T p)) = g (T n) - g (T 2) := by
  induction n,hn using Nat.le_induction with
  | base => norm_num [below_two]
  | succ p _ ih =>
    have he : below ((p+1:ℕ):ℝ) = if p.Prime then insert p (below p) else below p := by
      rw [below, Nat.ceil_natCast, Nat.primesBelow_succ, below, Nat.ceil_natCast]
    by_cases hp : p.Prime
    · have hn : p ∉ below (p:ℝ) := by simp [mem_below]
      rw [he,ite_eq_left hp,sum_insert hn,ih,Nat.cast_add,Nat.cast_one,next_cell hp]
      ring
    · rw [ite_eq_right hp] at he
      have ht : T ((p+1:ℕ):ℝ) = T p := by rw [T,T,he]
      rw [he,ht,ih]

theorem cells (g : ℝ → ℝ) (hz : 2 ≤ Z) :
    ∑ p ∈ below Z, (g (right p) - g (T p)) = g (T Z) - g (T 2) := by
  have hN : 2 ≤ ⌈Z⌉₊ := by exact_mod_cast hz.trans (Nat.le_ceil Z)
  have he : below (⌈Z⌉₊:ℝ) = below Z := by rw [below,Nat.ceil_natCast]; rfl
  have ht : T (⌈Z⌉₊:ℝ) = T Z := by rw [T,T,he]
  simpa only [he,ht] using cells_nat g hN

theorem basic_sum (x : ℝ) (hz : 2 ≤ Z) :
    ∑ p ∈ below Z, basic x p = L x * (1-V Z) := by
  have hT : (T 2)⁻¹ = eg := by
    rw [T, below_two, prod_empty, mul_one, inv_inv]
  calc
    _ = L x * (eg⁻¹ * ∑ p ∈ below Z, (-(right p)⁻¹ - -(T p)⁻¹)) := by
      rw [mul_sum,mul_sum]
      refine sum_congr rfl fun p hp => ?_
      rw [basic,telescope (mem_below.mp hp).2]
      ring
    _ = _ := by
      rw [cells (fun v => -v⁻¹) hz,hT,V,mul_inv_rev]
      have := eg_pos
      field_simp
      ring

theorem excess_nonneg (hl : 0 ≤ L x) (a : ℝ) (p : ℕ) : 0 ≤ excess x a p := by
  unfold excess basic V eps
  have := T_pos p
  have := eg_pos
  positivity

theorem excess_cell (x : ℝ) (ha : 0 < a) (hp : p.Prime) :
    excess x a p ≤ 2/(a*eg) * (eps x a (right p) - eps x a (T p)) := by
  let v := a*L x*((T p)⁻¹ - (right p)⁻¹)
  have he : exp v * eps x a (T p) = eps x a (right p) := by
    unfold eps
    rw [← exp_add]
    congr 1
    unfold v
    ring
  have h := mul_le_mul_of_nonneg_right (add_one_le_exp v) (eps_pos x a (T p)).le
  rw [he] at h
  have hg := eg_pos
  have he' : excess x a p = 2/(a*eg) * (v*eps x a (T p)) := by
    unfold excess basic v
    rw [telescope hp]
    field_simp
  rw [he']
  exact mul_le_mul_of_nonneg_left (by linarith only [h]) (by positivity)

theorem excess_sum (x : ℝ) (ha : 0 < a) (hz : 2 ≤ Z) :
    ∑ p ∈ below Z, excess x a p ≤ 2/(a*eg) * eps x a (T Z) := by
  have hg := eg_pos
  refine (sum_le_sum (s:=below Z) fun p hp =>
    excess_cell x ha (mem_below.mp hp).2).trans ?_
  rw [← mul_sum, cells (eps x a) hz]
  exact mul_le_mul_of_nonneg_left (sub_le_self _ (eps_pos _ _ _).le) (by positivity)

theorem generic (hloc : LocalBound) (hs : CellMass.ShiftOK) (h : Budget x Z a) :
    ∃ S y, Strategy x Z S y ∧
      (∑ p ∈ below Z, cost x p (S p) (y p)) ≤
        L x * (1-V Z) + 2/(a*eg)*eps x a (T Z) + 0.000000001 := by
  have hex : ∀ p ∈ below Z, ∃ S y, Permit x p S y ∧
      cost x p S y ≤ basic x p + excess x a p + if p = 2 then 0.000000001 else 0 := by
    intro p hp
    rcases (mem_below.mp hp).2.two_le.eq_or_lt with he|he
    · subst p
      obtain ⟨S,y,hy,hcost⟩ := choose_two hloc hs h
      refine ⟨S,y,hy,hcost.trans ?_⟩
      rw [ite_eq_left rfl]
      exact add_le_add (le_add_of_nonneg_right (excess_nonneg h.Lpos.le _ _)) le_rfl
    · obtain ⟨S,y,hy,hcost⟩ := choose_odd hloc hs h hp he
      exact ⟨S,y,hy,by rwa [ite_eq_right he.ne', add_zero]⟩
  choose! S y hperm hcost using hex
  refine ⟨S,y,⟨fun p hp => (hperm p hp).support,
    fun p hp => (hperm p hp).nonneg,fun p hp => (hperm p hp).head⟩, (sum_le_sum hcost).trans ?_⟩
  have hz : 2 ≤ Z := by linarith only [h.hz]
  have h₂ : 2 ∈ below Z := mem_below.mpr ⟨by norm_num; linarith only [h.hz],Nat.prime_two⟩
  rw [sum_add_distrib,sum_add_distrib,basic_sum x hz,sum_ite_eq',ite_eq_left h₂]
  exact add_le_add (add_le_add le_rfl (excess_sum x h.ha hz)) le_rfl

end Ptwo.SmallMarks
