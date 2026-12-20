import Ptwo.EarlyBin

/-! Directed rounding for the contribution of one square-root cell.
The integration variable for the price itself is the square of that
for the row estimate. -/
noncomputable section
open Finset
namespace Ptwo.Early
open Fixed Calc

variable {s : Strip} {a b i m : ℕ}

def density (s : Strip) (a b : ℕ) :=
  let U := s.ratio a
  let e := s.eta a b
  let D := s.delta b U
  value D ^ 2 / (value U * (1 - value e))

lemma delta_up {w : ℝ} (h : 0 < w) (hb : w ≤ value b) :
    lamsqrt - value s.alpha * (1-value (s.ratio a)) / w ≤
      value (s.delta b (s.ratio a)) := by
  have hu : s.ratio a ≤ S := value_le.mp (Fit.top_hi.trans_eq value_S.symm)
  have hb₀ : 0 < b := by
    apply (value_lt (a:=0) (b:=b)).mp
    rw [value_zero]
    exact h.trans_le hb
  rw [Strip.delta]
  apply le_trans _ (lower_sub _ _)
  rw [v_root]
  apply sub_le_sub_left
  refine (divL_le _ hb₀).trans (div_le_div₀ ?_ ?_ h hb)
  · exact mul_nonneg (nonneg _) (sub_nonneg.mpr Fit.top_hi)
  · have ht := mulL_le s.alpha (S-s.ratio a)
    rwa [value_sub hu,value_S] at ht

lemma node_mono (a b m : ℕ) : Monotone (node a b m) :=
  fun _ _ hij => Nat.add_le_add_left (Nat.div_le_div_right (Nat.mul_le_mul_left _ hij)) _
lemma node_zero (a b m : ℕ) : node a b m 0 = a := by simp [node]
lemma node_last (h : a ≤ b) (hm : 0 < m) : node a b m m = b := by
  rw [node,Nat.mul_div_cancel _ hm,Nat.add_sub_of_le h]

lemma chain (f : ℕ → ℝ) {x : ℝ} (hm : 0 < m) (hl : f 0 ≤ x) (hu : x ≤ f m) :
    ∃ i < m, f i ≤ x ∧ x ≤ f (i+1) := by
  induction m with
  | zero => omega
  | succ m ih =>
    rcases le_or_gt (f m) x with h|h
    · exact ⟨m,Nat.lt_succ_self _,h,hu⟩
    have hm' : 0 < m := by
      by_contra! ht
      have he : m = 0 := by omega
      rw [he] at h
      exact h.not_ge hl
    obtain ⟨i,hi,h₁,h₂⟩ := ih hm' h.le
    exact ⟨i,Nat.lt_succ_of_lt hi,h₁,h₂⟩

lemma cover {x : ℝ} (hm : 0 < m) (hl : value a ≤ x) (hu : x ≤ value b) :
    ∃ i < m, value (node a b m i) ≤ x ∧ x ≤ value (node a b m (i+1)) :=
  chain (fun i => value (node a b m i)) hm (by rw [node_zero];exact hl)
    (by rw [node_last (value_le.mp (hl.trans hu)) hm];exact hu)

lemma below_sumN {f : ℕ → ℕ} (hi : i < m) : f i ≤ sumN f m := by
  rw [rangeEq]
  exact single_le_sum (fun _ _ => Nat.zero_le _) (mem_range.mpr hi)

lemma eta_lt (h : price s a b < fail) : s.eta a b < S := by
  unfold price at h
  simp only at h
  split at h
  · assumption
  · exact (lt_irrefl _ h).elim

lemma eta_small (h : price s a b < fail) : value (s.eta a b) < 1 :=
  (value_lt.mpr (eta_lt h)).trans_eq value_S

lemma density_nonneg (h : price s a b < fail) : 0 ≤ density s a b :=
  div_nonneg (sq_nonneg _) (mul_nonneg (nonneg _)
    (sub_nonneg.mpr (eta_small h).le))

private lemma price_raw {U D e a b : ℕ} (hu : 0 < U) (he : e < S) (hab : a ≤ b) :
    (value b ^ 2 - value a ^ 2) * (value D^2 / (value U*(1-value e))) ≤
    value (divUp ((b*b-a*a)*(D*D)) (S*U*(S-e))) := by
  have hd : 0 < S*U*(S-e) := Nat.mul_pos (Nat.mul_pos S_pos hu) (Nat.sub_pos_of_lt he)
  have h₁ := le_ceil ((b*b-a*a)*(D*D)) hd
  have hs : 0 < (S:ℝ) := scale_pos
  have he' : (e:ℝ) < S := by exact_mod_cast he
  have hf := sub_pos.mpr he'
  have hu' : 0 < (U:ℝ) := by exact_mod_cast hu
  refine le_trans ?_ (div_le_div_of_nonneg_right h₁ hs.le)
  rw [Nat.cast_mul,Nat.cast_sub (Nat.mul_le_mul hab hab),Nat.cast_mul (S*U),Nat.cast_sub he.le]
  simp only [value,Nat.cast_mul]
  rw [show (1:ℝ)-e/(S:ℝ)=((S:ℝ)-e)/S by field_simp]
  exact le_of_eq (by field_simp)

lemma price_le (hab : a ≤ b) (h : price s a b < fail) :
    (value b^2-value a^2)*density s a b ≤ value (price s a b) := by
  have he := eta_lt h
  simp only [price,ite_eq_left he,density]
  exact price_raw (Fit.ratio_pos _ _) he hab

end Ptwo.Early
