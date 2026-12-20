import Ptwo.BilEnvelope

/-! Elementary majorants for the two finite harmonic sums. Explicit
antiderivative differences telescope, including a step crossing 2. -/
noncomputable section
open Finset Real
open scoped BigOperators
namespace Ptwo.Bil

private def primitive (m : ℝ) (G : ℝ → ℝ) (t : ℝ) :=
  if t ≤ 2 then m*t else G t

private lemma primitive_step {x y m e : ℝ} (hxy : x ≤ y)
    (G : ℝ → ℝ) (hG : G 2 = m*2) (he : e ≤ m)
    (hstep : ∀ t, 2 ≤ t → t ≤ y → (y-t)*e ≤ G y - G t) :
    (y-x)*e ≤ primitive m G y - primitive m G x := by
  by_cases hy : y ≤ 2
  · simp only [primitive,ite_eq_left hy,ite_eq_left (hxy.trans hy)]
    linarith [mul_le_mul_of_nonneg_left he (sub_nonneg.mpr hxy)]
  rw [primitive,ite_eq_right hy]
  by_cases hx : x ≤ 2
  · rw [primitive,ite_eq_left hx]
    linarith [hstep 2 le_rfl (not_le.mp hy).le, mul_le_mul_of_nonneg_left he
      (sub_nonneg.mpr hx)]
  · rw [primitive,ite_eq_right hx]
    exact hstep x (not_le.mp hx).le hxy

private lemma sum_primitive (f G : ℝ → ℝ) (C : ℝ) (h0 : G 0 = 0)
    (hb : ∀ x, 0 ≤ x → G x ≤ C)
    (hs : ∀ x y, 0 ≤ x → x < y → (y-x)*f y ≤ G y - G x)
    {t : ℝ} (ht : 0 < t) (N : ℕ) :
    (∑ n ∈ Icc 1 N, f (t*n)) ≤ C/t := by
  have h : t*(∑ n ∈ Icc 1 N, f (t*n)) ≤ G (t*N) := by
    induction N with
    | zero => simp [h0]
    | succ N ih =>
      rw [sum_Icc_succ_top (by omega), Nat.cast_add_one, mul_add t (∑ n ∈ Icc 1 N, f (t*n))]
      have hstep := hs (t*N) (t*(N+1)) (by positivity) (by linarith)
      linarith
  rw [le_div_iff₀ ht,mul_comm]
  exact h.trans (hb _ (by positivity))

lemma V_high {y : ℝ} (hy : 2 ≤ y) : V y = (2/y)^2 := by
  have hy' : 0 < y := by linarith
  exact min_eq_right (pow_le_one₀ (by positivity) ((div_le_one hy').mpr hy))

theorem sum_V {t : ℝ} (ht : 0 < t) (N : ℕ) :
    (∑ n ∈ Icc 1 N, V (t*n)) ≤ 4/t := by
  let G (x : ℝ) := 4-4/x
  apply sum_primitive V (primitive 1 G) 4 _ _ _ ht N
  · simp [primitive]
  · intro x hx
    unfold primitive G
    split
    · linarith
    · exact sub_le_self _ (by positivity)
  · intro x y hx hxy
    apply primitive_step hxy.le G (by unfold G;norm_num) (V_le y)
    intro u hu huy
    have hu0 : 0 < u := by linarith
    have hy := hu0.trans_le huy
    rw [V_high (hu.trans huy)]
    unfold G
    field_simp
    nlinarith [sq_nonneg (y-u)]

lemma V_sqrt_le {y : ℝ} (hy : 0 < y) : V y * Real.sqrt y ≤ Real.sqrt 2 := by
  rcases le_total y 2 with h|h
  · exact (mul_le_of_le_one_left (Real.sqrt_nonneg _) (V_le y)).trans (Real.sqrt_le_sqrt h)
  · rw [V_high h]
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow, Real.sq_sqrt hy.le, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    field_simp
    nlinarith [pow_le_pow_left₀ (by norm_num) h 3]

private lemma root_step {u y : ℝ} (hu : 2 ≤ u) (huy : u ≤ y) :
    (y-u)*(V y*Real.sqrt y) ≤
      (6*Real.sqrt 2 - 8/Real.sqrt y) - (6*Real.sqrt 2 - 8/Real.sqrt u) := by
  have hu0 : 0 < u := by linarith
  have hy := hu0.trans_le huy
  let a := Real.sqrt u
  let b := Real.sqrt y
  have ha : 0 < a := Real.sqrt_pos.mpr hu0
  have hb : 0 < b := Real.sqrt_pos.mpr hy
  have hab : a ≤ b := Real.sqrt_le_sqrt huy
  have h₁ : a^2 = u := Real.sq_sqrt hu0.le
  have h₂ : b^2 = y := Real.sq_sqrt hy.le
  rw [V_high (hu.trans huy)]
  change (y-u)*((2/y)^2*b) ≤ (6*Real.sqrt 2-8/b) - (6*Real.sqrt 2-8/a)
  rw [← h₁,← h₂]
  field_simp
  nlinarith [mul_nonneg (sq_nonneg (b-a)) (show 0 ≤ a+2*b by positivity)]

theorem sum_V_sqrt {t : ℝ} (ht : 0 < t) (N : ℕ) :
    (∑ n ∈ Icc 1 N, V (t*n) * Real.sqrt (t*n)) ≤ 8.5/t := by
  let G (x : ℝ) := 6*Real.sqrt 2-8/Real.sqrt x
  have h2 : 6*Real.sqrt 2 ≤ 8.5 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  have hG : G 2 = Real.sqrt 2*2 := by
    unfold G
    field_simp
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  apply sum_primitive (fun t ↦ V t * Real.sqrt t) (primitive (Real.sqrt 2) G)
    8.5 _ _ _ ht N
  · simp [primitive]
  · intro x hx
    unfold primitive G
    split
    · rename_i h
      nlinarith [Real.sqrt_nonneg 2,mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg 2)]
    · exact (sub_le_self _ (by positivity)).trans h2
  · intro x y hx hxy
    exact primitive_step hxy.le G hG (V_sqrt_le (hx.trans_lt hxy))
      (fun _ hu hu' ↦ root_step hu hu')

lemma V_sq_le (t : ℝ) : V t ^ 2 ≤ (2/t)^2 :=
  (pow_le_of_le_one (V_nonneg t) (V_le t) (by norm_num)).trans (min_le_right _ _)

lemma partial_square (N : ℕ) : (∑ n ∈ Icc 1 N, 1/(n:ℝ)^2) ≤ 7/4 := by
  by_cases h : 2 ≤ N
  · have h' : (∑ n ∈ Icc 1 N, 1/(n:ℝ)^2) + 1/(N:ℝ) ≤ 7/4 := by
      induction N,h using Nat.le_induction with
      | base => norm_num [show Icc (1:ℕ) 2 = {1,2} by decide]
      | succ n hn ih =>
        have h0 : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
        have hle : 1 / ((n:ℝ)+1)^2 + 1/((n:ℝ)+1) ≤ 1/(n:ℝ) := by
          field_simp
          nlinarith
        rw [sum_Icc_succ_top (by omega),Nat.cast_add_one]
        linarith
    exact (le_add_of_nonneg_right (by positivity)).trans h'
  · interval_cases N <;> norm_num

lemma sum_V_sq {t : ℝ} (ht : 0 < t) (N : ℕ) :
    (∑ n ∈ Icc 1 N, V (t*n)^2) ≤ 7/t^2 := by
  calc
    _ ≤ ∑ n ∈ Icc 1 N, (2/t)^2*(1/(n:ℝ)^2) := by
      apply sum_le_sum
      intro n _
      refine (V_sq_le _).trans_eq ?_
      simp only [div_eq_mul_inv,mul_inv_rev]; ring
    _ ≤ (2/t)^2*(7/4) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (partial_square N) (by positivity)
    _ = _ := by field_simp;norm_num

end Ptwo.Bil
