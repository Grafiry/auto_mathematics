import Ptwo.CellMass

/-!
# Refined upper bound on a single cell

Keep the left endpoint in the upper estimate for the gain. Applying
the lower estimate once more at the shifted argument pays for a
second shift. The resulting absolute error is independent of r.
-/

noncomputable section
open Real
namespace Ptwo.CellMass

variable {j f g : ℝ → ℝ} {a b r u v : ℝ} {q : ℕ}

theorem F_lipschitz (hj : Profile j) (ha : 0 < a) (huv : u ≤ v) :
    F j a v - F j a u ≤ v-u := by
  rcases le_or_gt v 0 with hv|hv
  · rw [F_zero hj ha hv, F_zero hj ha (huv.trans hv), sub_zero]
    exact sub_nonneg.mpr huv
  rcases le_or_gt u 0 with hu|hu
  · exact (sub_le_self _ (F_nonneg hj ha _)).trans
      ((F_le hj ha hv.le).trans (by linarith only [hu]))
  have hab : a ≤ a*v/u := (le_div_iff₀ hu).mpr (mul_le_mul_of_nonneg_left huv ha.le)
  have he : F j (a*v/u) v = (v/u)*F j a u := by
    rw [F,F,show v/(a*v/u) = u/a by field_simp]
    ring
  have hh := (F_mono_t hj ha hab v).trans_eq he
  have hq : 0 ≤ v/u-1 := sub_nonneg.mpr ((one_le_div hu).mpr huv)
  calc
    _ ≤ (v/u-1)*F j a u := by linarith only [hh]
    _ ≤ (v/u-1)*u := mul_le_mul_of_nonneg_left (F_le hj ha hu.le) hq
    _ = _ := by rw [sub_mul, div_mul_cancel₀ _ hu.ne', one_mul]

theorem left_gain (hj : Profile j) (ha : 0 < a) (hab : a ≤ b) (r : ℝ) :
    F j b r - F j a r ≤ (b-a)/a * F j a (r-a) := by
  obtain ⟨n,hn⟩ := exists_nat_gt (r/a)
  have hd : r-0 ≤ n*a := by rw [sub_zero]; exact ((div_lt_iff₀ ha).mp hn).le
  have h := gain_profile hj ha hab hd
  simp only [sub_zero] at h
  rw [← h]
  exact gain_bound ha hab (F_cont hj a) (F_nonneg hj ha _) (fun _ ht => F_mono_r hj ha ht) n

theorem cell_refined (hj : Profile j) (hp : q.Prime) (r : ℝ) :
    q * (F j (right q) r - F j (T q) r) ≤
      F j (right q) (r - T q) +
        (F j (right q) (r - T q) - F j (right q) (r - T q - right q)) / ((q:ℝ)-1) := by
  have ht := T_pos q
  have hp₁ := sub_pos.mpr (prime_gt hp)
  have hp₀ := zero_lt_one.trans (prime_gt hp)
  have h₁ := left_gain hj ht (right_gt hp).le r
  rw [right_diff hp,show T q/((q:ℝ)-1)/T q = 1/((q:ℝ)-1) by field_simp,
    one_div,inv_mul_eq_div,le_div_iff₀ hp₁] at h₁
  have h₂ := (cell_gain hj hp (r-T q)).1
  rw [← sub_le_iff_le_add',le_div_iff₀ hp₁]
  linarith only [mul_le_mul_of_nonneg_left h₁ hp₀.le,h₂]

theorem refined_iff (hp : q.Prime) (x a b : ℝ) :
    x ≤ a + (a-b)/((q:ℝ)-1) ↔
      x + (1/((q:ℝ)-1))*b ≤ factor q * a := by
  have h := sub_pos.mpr (prime_gt hp)
  rw [factor]
  field_simp
  constructor <;> intro h' <;> linarith only [h']

theorem gain_add (ha : 0 < a) (hf : Continuous f) (hg : Continuous g)
    (n : ℕ) (b r : ℝ) :
    gain n a (fun t => f t + g t) b r = gain n a f b r + gain n a g b r := by
  induction n generalizing b r with
  | zero => simp [gain]
  | succ n ih =>
    rw [gain,gain,gain,← intervalIntegral.integral_add (gain_int ha hf _ _ _) (gain_int ha hg _ _ _)]
    refine intervalIntegral.integral_congr fun s _ => ?_
    rw [ih]
    ring

theorem transfer_refined (hj : Profile j) (hp : q.Prime) (ha : 0 < a) (hab : a ≤ b)
    (hf : Continuous f) {n : ℕ} (hbudget : r ≤ n*a)
    (hhi : ∀ t ≤ r, f t ≤ F j a (t-T q) +
      (F j a (t-T q) - F j a (t-T q-right q))/((q:ℝ)-1)) :
    f r + gain n a f b r ≤ F j b (r-T q) +
      (F j b (r-T q) - F j b (r-T q-right q))/((q:ℝ)-1) := by
  let C := 1/((q:ℝ)-1)
  let k := T q + right q
  have hk := add_nonneg (T_pos q).le (right_pos hp).le
  have hg : Continuous (fun t => C * F j a (t-k)) :=
    ((F_cont hj a).comp (continuous_id.sub continuous_const)).const_mul C
  have hcmp : ∀ t ≤ r, f t + C*F j a (t-k) ≤ factor q * F j a (t-T q) := by
    intro t ht
    simpa only [sub_sub,C,k] using (refined_iff hp _ _ _).mp (hhi t ht)
  have he := transfer_hi (f:=fun t => f t + C*F j a (t-k)) hj ha hab (hf.add hg) hbudget (T_pos q).le hcmp
  rw [gain_add ha hf hg, gain_mul n a (fun t => F j a (t-k)), gain_profile hj ha hab
    ((sub_le_self _ hk).trans hbudget)] at he
  rw [refined_iff hp,sub_sub]
  change _ + C * F j b (r-k) ≤ _
  linarith only [he]

end Ptwo.CellMass
