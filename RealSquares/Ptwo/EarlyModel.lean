import Ptwo.EarlyApply

/-! The lower and upper marginal comparisons on the same quantile
cell use the same displacement bound. -/
noncomputable section
open Finset Real
namespace Ptwo.Early
open Pack Gram Fixed Calc

variable {v : Run} {x Z : ℝ} {p a b q : ℕ} {ρ : ℝ → ℝ}
  {A : Finset ℕ} {g : ℕ → ℝ} (M : Mark v x Z p ρ A g) (B : Band v x p a b)

def bump (v : Run) (a : ℕ) := divU (gap v) a

lemma bump_eq (v : Run) (a b : ℕ) :
    value (strip v a b).d = 2*value (bump v a) +
      value (divUp (bump v a) (v.pmin-1)) := by
  simp only [strip,bump,value_add,v_multiple,Nat.cast_ofNat]

namespace Mark
include M B

lemma gap_le (hq : q ∈ active A Z p) :
    r (T p) q - l (T p) q ≤ value (bump v a) := by
  obtain ⟨hq,hz,_⟩ := M.active_iff.mp hq
  have hℓ := M.valid.hlpos
  have hh := M.valid.gapp hz hq
  rw [r,l,← sub_div]
  apply le_trans _ (le_divU _ B.ap)
  calc
    _ ≤ value (gap v) * L x/T p :=
      div_le_div_of_nonneg_right hh (T_pos _).le
    _ = value (gap v) / l (L x) p := by rw [l,div_div_eq_mul_div]
    _ ≤ _ := div_le_div_of_nonneg_left (nonneg _) (pos B.ap) B.lower

lemma gap_le_half (hq : q ∈ active A Z p) :
    r (T p) q - l (T p) q ≤ value (strip v a b).d / 2 := by
  rw [bump_eq]
  linarith only [M.gap_le B hq,nonneg (divUp (bump v a) (v.pmin-1))]

lemma gap_again (hq : q ∈ active A Z p) :
    right q / ((q:ℝ)-1) / T p ≤ value (bump v a) +
      value (divUp (bump v a) (v.pmin-1)) := by
  obtain ⟨hp,hz,_⟩ := M.active_iff.mp hq
  have hm := M.gap_le B hq
  have hq₁ := sub_pos.mpr (prime_gt hp)
  have hv := sub_pos.mpr M.valid.pmin_gt
  have ht := T_pos p
  have hw := v_up (bump v a) (by have := M.valid.pmin;omega : 0 < v.pmin-1)
  rw [Nat.cast_sub (by have := M.valid.pmin;omega),Nat.cast_one] at hw
  have hR := (div_le_div_of_nonneg_left (nonneg _) hv
    (sub_le_sub_right (M.valid.Zmin.trans hz) 1)).trans hw
  calc
    _ = (r (T p) q-l (T p) q) + (r (T p) q-l (T p) q)/((q:ℝ)-1) := by
      rw [r,l,right,factor]
      field_simp
      ring
    _ ≤ _ := add_le_add hm ((div_le_div_of_nonneg_right hm hq₁.le).trans hR)

omit M B in
lemma shifted_mass (q : ℕ) :
    F (cumulative ρ) (T p) (rad v x p - T q) =
      T p * cumulative ρ (scaleZ v x p-l (T p) q) := by rw [F,sub_div,scaleZ,l]

lemma marginal (hd : Dickman ρ) (hq : q ∈ active A Z p) {w : ℝ}
    (hw : w ∈ Set.Icc (leftRoot (T p) q) (rightRoot (T p) q)) :
    J A g q ≤ beta*T p * (cumulative ρ (scaleZ v x p - w^2) + value (strip v a b).d) := by
  have hq' := M.data.prime q hq
  have ht := T_pos p
  have h₁ := pow_le_pow_left₀ (root_pos ht q).le hw.1 2
  have h₂ := pow_le_pow_left₀ ((root_pos ht q).le.trans hw.1) hw.2 2
  rw [leftRoot,Real.sq_sqrt (lpos ht q).le] at h₁
  rw [rightRoot,Real.sq_sqrt (rpos ht hq').le] at h₂
  have h₃ := CellMass.F_lipschitz hd.profile zero_lt_one (sub_le_sub_left h₁ (scaleZ v x p))
  simp only [F,div_one,one_mul] at h₃
  have hh := M.measure.absolute hd.profile beta_pos q hq' (M.q3 hq) (earlier hq)
  rw [shifted_mass] at hh
  refine hh.trans ?_
  rw [mul_assoc beta, bump_eq]
  apply mul_le_mul_of_nonneg_left _ beta_pos.le
  have h₄ := (div_le_iff₀ ht).mp (M.gap_again B hq)
  have he : cumulative ρ (scaleZ v x p - l (T p) q) ≤
      cumulative ρ (scaleZ v x p-w^2) + value (bump v a) := by
    linarith only [h₃,h₂,M.gap_le B hq]
  linarith only [h₄,mul_le_mul_of_nonneg_left he ht.le]

theorem input (hd : Dickman ρ) :
    Input A (active A Z p) g (cumulative ρ) (beta*T p) (T p)
      (scaleZ v x p) (value (strip v a b).d) (strip v a b).pmin := by
  have hp : ∀ q ∈ active A Z p, Nat.Prime q := M.data.prime
  have h₀ : 0 < ((strip v a b).pmin:ℝ) := by exact_mod_cast M.valid.hpmin
  refine ⟨M.data, mul_pos beta_pos (T_pos p),T_pos p,M.zpos,(M.fit B).dpos,h₀,
    rootCells (T_pos p) (by norm_num) hp (fun _ hq => M.root_quarter B hq)
      (fun _ hq => M.root_top hq),
    fun q hq => M.valid.Zmin.trans (M.active_iff.mp hq).2.1, fun q hq => M.gap_le_half B hq,
    ?_, fun q hq => J_pos M.data hq (M.active_iff.mp hq).2.2,
    fun q hq => M.measure.le_G q (hp q hq) (M.q3 hq) (earlier hq),?_,
    fun q hq _ hw => M.marginal B hd hq hw,?_⟩
  · rw [M.measure.mass,F,mul_assoc,scaleZ]
  · intro q hq
    have hu := M.measure.lower q (hp q hq) (M.q3 hq) (earlier hq)
    rwa [F,sub_div,← mul_assoc] at hu
  · intro q hq k hk hqk
    have he := M.measure.pair q k (hp q hq) (hp k hk) hqk (M.q3 hq) (M.q3 hk)
      (earlier hq) (earlier hk)
    rwa [F,sub_div,sub_div,← mul_assoc] at he

theorem model (hr : Rosser23) (ha : AxlerProduct) (hd : Dickman ρ) :
    RowModel (strip v a b) (level (strip v a b) v.fine)
      A (active A Z p) g ρ (T p) (scaleZ v x p) (head x p) := by
  refine ⟨M.input B hd, M.fit B,fun q hq => M.root_x B hq,M.alpha_le B hr ha,
    show 3 ≤ v.pmin by have := M.valid.pmin;omega,?_,B.amount⟩
  unfold level
  split
  · exact Nat.one_pos
  · exact M.valid.fine

end Mark
end Ptwo.Early
