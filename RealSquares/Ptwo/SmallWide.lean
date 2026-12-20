import Ptwo.SmallWidePack
import Ptwo.SmallWideVerified

/-!
# The nineteen small-prime budgets

The analytic branch covers the last eight parameter rows. In the
first eleven rows the fixed-point sum is augmented by one short
constant panel covering the full unmeshed interval, and by the
separate charge at two.
-/

noncomputable section
open Real Finset Ptwo.Fixed
namespace Ptwo.SmallWide

variable {x Z : ℝ} {ρ : ℝ → ℝ} {M A E : ℕ}

namespace Scene
variable (s : Scene x Z M A E)
include s

theorem grid_total :
    ∑ i ∈ range 257, (-value (node A i) - -value (node A (i+1))) * fee M A i ≤
      value (amount M A) + 0.000099 := by
  rw [sum_range_succ]
  apply add_le_add
  · have he : amount M A = ∑ i ∈ range 256, term M A i := by
      rw [amount,← List.sum_toFinset _ (List.nodup_range (n:=256))]
      rw [show (List.range 256).toFinset = range 256 by ext i; simp]
    rw [he]
    have hv (I : Finset ℕ) (f : ℕ → ℕ) : value (∑ i ∈ I, f i) = ∑ i ∈ I, value (f i) := by
      simp only [value,Nat.cast_sum,div_eq_mul_inv,sum_mul]
    rw [hv]
    refine sum_le_sum fun i hi => ?_
    have h := mem_range.mp hi
    rw [node,node,ite_eq_left h.le,ite_eq_left (by omega : i+1 ≤ 256),
      fee,ite_eq_left h,neg_sub_neg,← value_sub (grid_mono A (Nat.le_succ i))]
    exact le_mulU _ _
  · rw [show value (node A 256) = 20 by
      rw [node,ite_eq_left le_rfl,s.grid_end]; norm_num [value,S]]
    rw [show value (node A (256+1)) = 136 by
      rw [node,ite_eq_right (by decide : ¬ (256:ℕ)+1 ≤ 256)]
      norm_num [value,S]]
    rw [fee,ite_eq_right (by decide : ¬(256:ℕ) < 256)]
    norm_num

theorem summed_price (h : Dickman ρ) :
    ∑ p ∈ primes Z, price (cumulative ρ) x p ≤ value (amount M A) + 0.000099 := by
  refine le_trans ?_ s.grid_total
  refine Pack.panels s.cells (I:=range 257) (L:=fun i => -value (node A (i+1)))
    (R:=fun i => -value (node A i)) (B:=fee M A)
    (fun _ hi => neg_le_neg (mono (s.node_pair (mem_range.mp hi))))
    (fun _ _ => fee_nn _ _ _) ?_
  exact fun _ hp _ hu => s.cell_price h hp hu

theorem result (hrs : Rosser23) (ha : AxlerProduct) (h : Dickman ρ) :
    ∃ S y, SmallMarks.Strategy x Z S y ∧
      (∑ p ∈ below Z, cost x p (S p) (y p)) ≤ L x * (1-V Z) + (E:ℝ)/1000000 := by
  have hex : ∀ p ∈ below Z, ∃ S y, SmallMarks.Permit x p S y ∧
      cost x p S y ≤ SmallMarks.basic x p +
        (if 3 ≤ p then price (cumulative ρ) x p else 0) +
        (if p = 2 then 0.000000001 else 0) := by
    intro p hp
    have hpr := (mem_below.mp hp).2
    rcases hpr.two_le.eq_or_lt with he|he
    · subst p
      simpa using choose_two s.hx s.hl
    · simpa only [ite_eq_left (show 3 ≤ p from he),ite_eq_right he.ne',add_zero] using
        choose_odd hrs ha h s.hx s.hl hpr he (s.Tle hp)
  choose! S y hw hc using hex
  refine ⟨S,y,⟨fun p hp => (hw p hp).support,fun p hp => (hw p hp).nonneg,
    fun p hp => (hw p hp).head⟩,(sum_le_sum hc).trans ?_⟩
  have hz : 2 ≤ Z := by linarith only [s.hz]
  have h₂ : 2 ∈ below Z := mem_below.mpr
    ⟨by norm_num; linarith only [s.hz],Nat.prime_two⟩
  rw [sum_add_distrib,sum_add_distrib,SmallMarks.basic_sum x hz,← sum_filter,
    sum_ite_eq',ite_eq_left h₂]
  have he := mono s.cost
  rw [value_add,show value 1000000 = 0.0001 by norm_num [value,Fixed.S],micro_value] at he
  have hh := s.summed_price h
  unfold primes at hh
  linarith only [he,hh]

end Scene

theorem group (hrs : Rosser23) (ha : AxlerProduct) (hd : DickmanLaw)
    {x Z : ℝ} {Hmax A E : ℕ} (hx : 1 ≤ x) (hl : 21.75 ≤ L x) (hz : 37 ≤ Z)
    (hhi : Hmax = 0 ∨ L x ≤ (Hmax:ℝ)/1000000) (ht : T Z/L x ≤ (A:ℝ)/1000000)
    (hok : check Hmax A E = true) :
    ∃ S y, SmallMarks.Strategy x Z S y ∧
      (∑ p ∈ below Z, cost x p (S p) (y p)) ≤ L x * (1-V Z) + (E:ℝ)/1000000 := by
  rw [check,Bool.or_eq_true] at hok
  rcases hok with hw|he
  · simp only [Bool.and_eq_true,decide_eq_true_eq] at hw
    have hA : (A:ℝ) ≤ 50000 := by exact_mod_cast hw.1
    have hE : 30 ≤ (E:ℝ) := by exact_mod_cast hw.2
    have hL : 0 < L x := by linarith
    have htz : T Z ≤ 0.05 * L x := (div_le_iff₀ hL).mp (by linarith only [ht,hA])
    obtain ⟨S,y,hy,hc⟩ := SmallMarks.wide localBound hrs ha hx hl
      (by linarith only [hz] : 3 ≤ Z) htz
    exact ⟨_,_,hy,hc.trans (add_le_add le_rfl (by linarith only [hE]))⟩
  · have he' := ready_of he
    have hm := hhi.resolve_left he'.mpos.ne'
    obtain ⟨ρ,hρ⟩ := hd
    have s : Scene x Z Hmax A E := ⟨he',hx,hl,hm,hz,ht⟩
    exact s.result hrs ha hρ

end Ptwo.SmallWide
