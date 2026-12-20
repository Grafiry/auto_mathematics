import Ptwo.HighGroup

/-! A whole Mertens block permits a sharper Cauchy factor than an
arbitrary dyadic subset. It doubles the available squared-error budget. -/
noncomputable section
open Real Finset
open scoped BigOperators
namespace Ptwo.High

private lemma mass_product (A : Finset ℕ) (hA : ∀ p ∈ A, p.Prime) :
    1 + (∑ p ∈ A, 1/(p:ℝ)) ≤ ∏ p ∈ A, Ptwo.factor p := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert p A h ih =>
    have hp := prime_gt (hA p (mem_insert_self _ _))
    have hp' := hA p (mem_insert_self _ _)
    have hp0 : 0 < (p:ℝ) := by linarith
    have h1 : 0 < (p:ℝ)-1 := by linarith
    have hfac : 1+1/(p:ℝ) ≤ Ptwo.factor p := by
      unfold Ptwo.factor
      field_simp
      nlinarith
    have hsum : 0 ≤ ∑ q ∈ A, 1/(q:ℝ) := sum_nonneg fun _ _ ↦ by positivity
    rw [sum_insert h,prod_insert h]
    refine le_trans ?_ (mul_le_mul hfac (ih (fun q hq ↦ hA q (mem_insert_of_mem hq)))
      (by positivity) (zero_le_one.trans (factor_gt hp').le))
    nlinarith [mul_nonneg (by positivity : 0 ≤ 1/(p:ℝ)) hsum]

lemma mass_upper (hax : AxlerProduct) {u : ℝ} (hu : 100 ≤ u) : mass u ≤ 0.7/u := by
  have hs : below (Real.exp u) ⊆ below (Real.exp (u+width)) :=
    below_mono (Real.exp_le_exp.mpr (le_add_of_nonneg_right width_pos.le))
  have h1 := (Product.large_open hax (Real.exp_le_exp.mpr
    (show 18 ≤ u by linarith))).1
  have h2 := (Product.large_open hax (Real.exp_le_exp.mpr
    (show 18 ≤ u+width by linarith [width_pos]))).1
  rw [Real.log_exp,abs_le] at h1 h2
  have he : T (Real.exp u) * ∏ p ∈ group u, Ptwo.factor p = T (Real.exp (u+width)) := by
    unfold T
    rw [mul_assoc,mul_comm (∏ p ∈ below (Real.exp u), Ptwo.factor p)]
    exact congrArg (fun t ↦ eg⁻¹*t) (prod_sdiff hs)
  have hl := (mul_le_mul_of_nonneg_left (mass_product (group u)
    (fun _ h ↦ (mem_group.mp h).1)) (T_pos (Real.exp u)).le).trans_eq he
  have hm : 0 ≤ mass u := sum_nonneg fun _ _ ↦ by positivity
  change T (Real.exp u) * (1+mass u) ≤ _ at hl
  have hh : (u-0.0002)*mass u ≤ 0.6804 := by
    unfold width at *
    nlinarith [mul_le_mul_of_nonneg_right (show u-0.0002 ≤ T (Real.exp u) by linarith) hm]
  have ha : mass u ≤ 0.01 := by nlinarith
  rw [le_div_iff₀ (by linarith : 0 < u)]
  linarith

lemma group_card (hax : AxlerProduct) {u : ℝ} (hu : 100 ≤ u) :
    ((group u).card:ℝ) ≤ 1.5*Real.exp u/u := by
  have hu0 : 0 < u := by linarith
  calc
    _ = ∑ _p ∈ group u, (1:ℝ) := by simp
    _ ≤ 2*Real.exp u * mass u := by
      rw [mass,mul_sum]
      apply sum_le_sum
      intro p hp
      obtain ⟨hpr,_,hhi⟩ := group_dyadic hp
      rw [mul_one_div,one_le_div (zero_lt_one.trans (prime_gt hpr))]
      exact hhi
    _ ≤ 2*Real.exp u * (0.7/u) :=
      mul_le_mul_of_nonneg_left (mass_upper hax hu) (by positivity)
    _ ≤ _ := by field_simp;norm_num

open Bil in
theorem sharp_group (hax : AxlerProduct) {x u r K : ℝ} (hx : 1 ≤ x)
    (hu : 100 ≤ u) (_hr : 0 ≤ r) (hk : 0 < K) (hK : KBound (Real.exp r) K)
    (hbudget : bilErrorSq (H x) (Real.exp u) (Real.exp r) K ≤ 2*(0.13/(u+1))^2)
    (y : ℕ → ℝ) :
    (∑ p ∈ group u, cost x p (Full.support r) y) ≤
      Full.halfNorm (Real.exp r) 0.2 (Full.support r) y * mass u := by
  let P := Real.exp u
  let R := Real.exp r
  let A := group u
  let S := Full.support r
  let Q := halfNorm R S y
  have hp : 0 < P := Real.exp_pos _
  have hr0 : 0 < R := Real.exp_pos _
  have hu0 : 0 < u := by linarith
  have hp7 : 7 ≤ P := by unfold P; linarith [Real.add_one_le_exp u]
  have hc : Support S R := fun _ h ↦ Full.mem_support.mp h
  have hsub : A ⊆ sample P := by
    intro p h
    exact mem_Icc.mpr ⟨Nat.ceil_le.mpr (group_dyadic h).2.1,Nat.le_floor (group_dyadic h).2.2⟩
  have hsum := (sum_le_sum_of_subset_of_nonneg
    (f:=fun n ↦ ‖full S y x P n‖^2) hsub (fun _ _ _ ↦ sq_nonneg _)).trans
      (full_mean hx hp7 hr0 hk hc hK y)
  have hcs : (∑ p ∈ A, ‖full S y x P p‖)^2 ≤ A.card * ∑ p ∈ A, ‖full S y x P p‖^2 := by
    simpa using sum_mul_sq_le_sq_mul_sq A (fun _ ↦ (1:ℝ)) (fun p ↦ ‖full S y x P p‖)
  have hle := hcs.trans (mul_le_mul (group_card hax hu) hsum
    (sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity))
  have hQ : 0 ≤ Q := halfNorm_nonneg _ _ _
  have hB : 12/u * meanScale x P R K ≤ 2*(0.13/(u+1))^2 := by
    rw [bilErrorSq,Real.log_exp] at hbudget
    exact hbudget
  have hnorm : 2/P*(∑ p ∈ A, ‖full S y x P p‖) ≤ Q*(0.13/(u+1)) := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow, mul_pow Q]
    calc
      _ ≤ (2/P)^2 * (1.5*P/u * (P * meanScale x P R K * Q^2)) :=
        mul_le_mul_of_nonneg_left hle (sq_nonneg _)
      _ = Q^2/2*(12/u*meanScale x P R K) := by field_simp;ring
      _ ≤ Q^2/2*(2*(0.13/(u+1))^2) :=
        mul_le_mul_of_nonneg_left hB (by positivity)
      _ = _ := by ring
  have habs := (abs_le.mp ((average_abs hx hp hc y (fun p (h:p∈A) ↦ group_dyadic h)).trans hnorm)).2
  have hm : 0.13/(u+1) ≤ 0.2*mass u :=
    le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left (mass_lower hax hu) (by norm_num))
  have hmul := mul_le_mul_of_nonneg_left hm hQ
  rw [half_identity]
  change (∑ p ∈ A, cost x p S y) ≤ (sqNorm S y + 0.2*Q) * (∑ p ∈ A, 1/(p:ℝ))
  change Q * (0.13/(u+1)) ≤ Q * (0.2*(∑ p ∈ A, 1/(p:ℝ))) at hmul
  linarith only [habs,hmul]

end Ptwo.High
