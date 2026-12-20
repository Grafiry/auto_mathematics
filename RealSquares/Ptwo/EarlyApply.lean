import Ptwo.EarlyMark
import Ptwo.EarlySumDefs

/-! Geometric enclosure on a single logarithmic strip. -/
noncomputable section
open Finset Real
namespace Ptwo.Early
open Pack Fixed Calc Gram

structure Band (v : Run) (x : ℝ) (p a b : ℕ) : Prop where
  lower : value a ≤ l (L x) p
  upper : l (L x) p ≤ value b
  hi : value b ≤ 0.36
  ap : 0 < a
  pos : 0 < mulL a v.low
  min : S/2 < (strip v a b).g
  approved : admiss (strip v a b)
  amount : innerSum (strip v a b) (level (strip v a b) v.fine) < fail

variable {v : Run} {x Z : ℝ} {p a b i q : ℕ} {ρ : ℝ → ℝ} {s : ℝ}
  {A : Finset ℕ} {g : ℕ → ℝ} (M : Mark v x Z p ρ A g)

include M
theorem mk_band (hr : Rosser23) (ha : AxlerProduct)
    (hi : i < v.n) (hs : Touch v x p (outer v i) (outer v (i+1)) s) :
    Band v x p (Calc.init v (outer v i) (outer v (i+1))) (outer v (i+1)) := by
  have h := M.valid
  have htest := (below_sumN (f:=bill v) hi).trans_lt h.test
  simp only [bill,rate] at htest
  split at htest
  · rename_i hh
    obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := hh
    have hu := h.band_bounds hr ha M.member hs
    refine ⟨hu.1,hu.2,?_,h₁,h₂,h₃,h₄,h₅⟩
    have he : v.a ≤ endPt v := value_le.mp
      ((h.prime_start M.member).trans ((span h.hlpos M.prime).le.trans (h.prime_top M.member hr ha)))
    have hne := node_mono v.a (endPt v) v.n (show i+1 ≤ v.n by omega)
    rw [node_last he h.n] at hne
    exact (Fixed.mono hne).trans h.ep
  · exact (lt_irrefl _ htest).elim

namespace Mark
variable (B : Band v x p a b)
include B

lemma bpos : 0 < b := value_lt.mp (by rw [value_zero]; exact (lpos M.valid.hlpos _).trans_le B.upper)
lemma fit : Fit (strip v a b) (scaleZ v x p) := by
  have ht := lpos M.valid.hlpos p
  have hh : 0 ≤ scaleZ v x p := M.zpos.le
  refine ⟨B.approved,M.valid.hpmin,?_,?_⟩
  · rw [strip]
    apply pos_arg hh
    rw [v_half,M.z_eq]
    apply sub_le_sub_right
    exact (divL_le _ (M.bpos B)).trans
      (div_le_div_of_nonneg_left (nonneg _) ht B.upper)
  · rw [M.z_eq,strip]
    apply le_trans _ (lower_sub _ _)
    rw [v_half]
    exact sub_le_sub_right ((div_le_div_of_nonneg_left (nonneg _) (pos B.ap) B.lower).trans
      (le_divU _ B.ap)) _

lemma alpha_le (hr : Rosser23) (ha : AxlerProduct) :
    sqrt (T p) * value (strip v a b).alpha ≤ head x p := by
  have ht := T_pos p
  have hv := M.valid.hlpos
  have hp := M.valid.zp.trans_le (Repeat.mem_marks.mp M.member).2.1
  have hp' := Product.log_le hr ha hp
  have h₀ : value (divL S b - 10000120500) ≤ (L x-log p)/T p := by
    have hh : 0 ≤ L x-log p := M.head_sq ▸ sq_nonneg _
    apply pos_arg (div_nonneg hh ht.le)
    rw [v_lam]
    have h₁ := (divL_le S (M.bpos B)).trans
      (div_le_div_of_nonneg_left (nonneg _) (lpos hv _) B.upper)
    rw [value_S,l,one_div,inv_div] at h₁
    apply (sub_le_sub_right h₁ lam).trans
    rw [div_sub' ht.ne',div_le_div_iff_of_pos_right ht]
    linarith only [hp']
  have hn : 0 ≤ head x p := sqrt_nonneg _
  rw [← sq_le_sq₀ (by have := nonneg (strip v a b).alpha; positivity) hn,
    M.head_sq, mul_pow,Real.sq_sqrt ht.le]
  apply (le_div_iff₀' ht).mp
  have hu := sqrtL_le (divL S b - 10000120500)
  simp only [strip]
  exact ((pow_le_pow_left₀ (nonneg _) hu 2).trans_eq (sq_sqrt (nonneg _))).trans h₀

lemma root_start (hq : q ∈ active A Z p) :
    sqrt (value v.a / value b) ≤ leftRoot (T p) q := by
  have hx := M.valid.hlpos
  have hq' := (M.active_iff.mp hq).2.1
  have hu := M.valid.lo.trans (div_le_div_of_nonneg_right (T_mono hq') hx.le)
  apply sqrt_le_sqrt
  rw [show l (T p) q = (T q/L x)/(l (L x) p) by rw [l,l,div_div_div_cancel_right₀ hx.ne']]
  exact div_le_div₀ (by have := T_pos q; positivity) hu (lpos hx _) B.upper

lemma root_quarter (hq : q ∈ active A Z p) : 1/4 ≤ leftRoot (T p) q := by
  apply le_trans _ (M.root_start B hq)
  rw [Real.le_sqrt (by norm_num) (div_nonneg (nonneg _) (nonneg _)),le_div_iff₀ (pos (M.bpos B))]
  linarith only [M.valid.a,B.hi]

lemma root_x (hq : q ∈ active A Z p) : value (strip v a b).x0 ≤ leftRoot (T p) q :=
  (sqrtL_le _).trans ((sqrt_le_sqrt (divL_le _ (M.bpos B))).trans (M.root_start B hq))

omit B in
lemma root_top (hq : q ∈ active A Z p) : rightRoot (T p) q ≤ 1 := by
  rw [rightRoot, Real.sqrt_le_iff,one_pow]
  exact ⟨zero_le_one,(div_le_one (T_pos p)).mpr
    (right_le_T (M.data.prime _ hq) (earlier hq))⟩

end Mark
end Ptwo.Early
