import Ptwo.CellMassGain

/-!
# Exact finite transport of a shifted distribution function

The depth n is sufficient at any radius r ≤ n a. Larger shifts
can only decrease the depth required. The lower and upper comparisons
on all smaller radii then pass to the next endpoint.
-/

noncomputable section
open MeasureTheory
namespace Ptwo.CellMass

variable {j f : ℝ → ℝ} {a b r k C : ℝ} {n : ℕ} {p : ℕ}

theorem gain_profile (hj : Profile j) (ha : 0 < a) (hab : a ≤ b)
    (hbudget : r-k ≤ n*a) :
    gain n a (fun t => F j a (t-k)) b r = F j b (r-k) - F j a (r-k) := by
  induction n generalizing b r with
  | zero =>
    have hr : r-k ≤ 0 := by simpa using hbudget
    rw [gain, F_zero hj (ha.trans_le hab) hr, F_zero hj ha hr, sub_zero]
  | succ n ih =>
    rw [gain, F_integral hj ha hab]
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [Set.uIcc_of_le hab] at hs
    have ht := ha.trans_le hs.1
    have hrec : r-s-k ≤ n*a := by
      rw [Nat.cast_succ, add_mul, one_mul] at hbudget
      linarith only [hbudget,hs.1]
    rw [ih hs.1 hrec, add_sub_cancel, max_eq_right hs.1, F, mul_div_cancel_left₀ _ ht.ne']
    rw [show r-s-k = r-k-s by ring]

theorem transfer_lo (hj : Profile j) (ha : 0 < a) (hab : a ≤ b)
    (hf : Continuous f) (hbudget : r ≤ n*a) (hk : 0 ≤ k)
    (hlo : ∀ t ≤ r, C*F j a (t-k) ≤ f t) :
    C*F j b (r-k) ≤ f r + gain n a f b r := by
  have hc : Continuous (fun t => C*F j a (t-k)) :=
    ((F_cont hj _).comp (continuous_id.sub continuous_const)).const_mul _
  have hm := gain_mono (r:=r) ha hab hc hf
    (fun t ht => hlo t (ht.trans (sub_le_self _ ha.le))) n
  rw [gain_mul n a (fun t => F j a (t-k)), gain_profile hj ha hab
    ((sub_le_self _ hk).trans hbudget)] at hm
  linarith only [hm,hlo r le_rfl]

theorem transfer_hi (hj : Profile j) (ha : 0 < a) (hab : a ≤ b)
    (hf : Continuous f) (hbudget : r ≤ n*a) (hk : 0 ≤ k)
    (hhi : ∀ t ≤ r, f t ≤ C*F j a (t-k)) :
    f r + gain n a f b r ≤ C*F j b (r-k) := by
  have hc : Continuous (fun t => C*F j a (t-k)) :=
    ((F_cont hj _).comp (continuous_id.sub continuous_const)).const_mul _
  have hm := gain_mono (r:=r) ha hab hf hc
    (fun t ht => hhi t (ht.trans (sub_le_self _ ha.le))) n
  rw [gain_mul n a (fun t => F j a (t-k)), gain_profile hj ha hab
    ((sub_le_self _ hk).trans hbudget)] at hm
  linarith only [hm,hhi r le_rfl]

theorem transfer_lower (hj : Profile j) (ha : 0 < a) (hab : a ≤ b)
    (hf : Continuous f) (hbudget : r ≤ n*a) (hk : 0 ≤ k)
    (hlo : ∀ t ≤ r, F j a (t-k) ≤ f t) :
    F j b (r-k) ≤ f r + gain n a f b r := by
  simpa only [one_mul] using transfer_lo (C:=1) hj ha hab hf hbudget hk
    (fun t ht => by rw [one_mul]; exact hlo t ht)

theorem new_factor_lower (hj : Profile j) (hp : p.Prime)
    (hf : Continuous f) (hbudget : r ≤ n*T p) (hk : 0 ≤ k)
    (hlo : ∀ t ≤ r, F j (T p) (t-k) ≤ f t) :
    F j (right p) (r-k-right p) ≤ p * gain n (T p) f (right p) r := by
  have ht := T_pos p
  have hc : Continuous (fun t => F j (T p) (t-k)) :=
    (F_cont hj _).comp (continuous_id.sub continuous_const)
  have hm := gain_mono (r:=r) ht (right_gt hp).le hc hf
    (fun t h => hlo t (h.trans (sub_le_self _ ht.le))) n
  rw [gain_profile hj ht (right_gt hp).le ((sub_le_self _ hk).trans hbudget)] at hm
  exact (cell_gain hj hp (r-k)).1.trans (mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg _))

theorem gain_capacity (hj : Profile j) (hp : p.Prime)
    (hf : Continuous f) (hc : 0 < C) {u v : ℝ} (hstep : v ≤ T p)
    (hbound : ∀ t ≤ r, f t ≤ F j (T 3) (t-u) / C) (n : ℕ) :
    gain n (T p) f (right p) r ≤ F j (T 3) (r-(u+v)) / (C*((p:ℝ)-1)) := by
  let d := F j (T 3) (r-(u+v)) / C
  have hd : 0 ≤ d := div_nonneg (F_nonneg hj (T_pos _) _) hc.le
  have h : ∀ t ≤ r-T p, f t ≤ d := by
    intro t ht
    refine (hbound t (ht.trans (sub_le_self _ (T_pos _).le))).trans ?_
    exact div_le_div_of_nonneg_right
      (F_mono_r hj (T_pos _) (by linarith only [ht,hstep] : t-u ≤ r-(u+v))) hc.le
  refine (gain_bound (T_pos _) (right_gt hp).le hf hd h n).trans_eq ?_
  rw [right_diff hp]
  have := T_pos p
  have := sub_pos.mpr (prime_gt hp)
  unfold d
  field_simp

end Ptwo.CellMass
