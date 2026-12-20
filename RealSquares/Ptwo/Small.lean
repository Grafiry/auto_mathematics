import Ptwo.PrimePairs

noncomputable section
namespace Ptwo

theorem tiny {x : ℝ} (hx : 1 ≤ x) (hu : x < 37) :
    ∃ m : ℕ, x^2 < m ∧ (m:ℝ) < (x+1)^2 ∧ Omega m ≤ 2 := by
  let k := ⌊x⌋₊
  have hx₀ : 0 ≤ x := by linarith
  have hk : 1 ≤ k := (Nat.one_le_floor_iff x).mpr hx
  have hk' : k ≤ 36 := by
    have : k < 37 := (Nat.floor_lt hx₀).mpr (by norm_num; exact hu)
    omega
  have ha : (k:ℝ) ≤ x := Nat.floor_le hx₀
  have hb : x < (k:ℝ)+1 := Nat.lt_floor_add_one x
  obtain ⟨⟨p,hp,hp₁,hp₂⟩,q,hq,hq₁,hq₂⟩ := finite_pairs k hk hk'
  by_cases h : x^2 ≤ (k:ℝ)*(k+1)
  · have hl : (k:ℝ)*(k+1) < p := by exact_mod_cast hp₁
    have ht : (p:ℝ) < ((k:ℝ)+1)^2 := by exact_mod_cast hp₂
    exact ⟨p,h.trans_lt hl,ht.trans_le (by gcongr),(prime_omega hp).le.trans (by decide)⟩
  · have hl : ((k:ℝ)+1)^2 < q := by exact_mod_cast hq₁
    have ht : (q:ℝ)+1 ≤ ((k:ℝ)+1)*(k+2) := by exact_mod_cast hq₂
    exact ⟨q,(show x^2 < ((k:ℝ)+1)^2 by gcongr).trans hl,
      by nlinarith only [h,ha,ht],(prime_omega hq).le.trans (by decide)⟩

theorem small_log_limit {x : ℝ} (hx : 1 ≤ x) (hl : L x ≤ 21.75) :
    (x+1)^2 - 1 ≤ 10^19 := by
  have hp : 0 < x+1 := by linarith
  have he : (x+1)^4 ≤ Real.exp 87 := by
    have h : (4:ℝ)*L x ≤ 87 := by linarith
    have he := Real.exp_le_exp.mpr h
    rw [show (4:ℝ) = (↑(4:ℕ) : ℝ) by norm_num, Real.exp_nat_mul,L,Real.exp_log hp] at he
    exact he
  have he' : Real.exp 87 < (10^19:ℝ)^2 := by
    rw [show (87:ℝ) = (↑(87:ℕ) : ℝ) * 1 by norm_num,Real.exp_nat_mul]
    exact lt_of_le_of_lt (pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_d9.le 87)
      (by norm_num)
  have : (x+1)^2 ≤ (10^19:ℝ) :=
    (sq_le_sq₀ (by positivity) (by positivity)).mp (by rw [← pow_mul]; exact he.trans he'.le)
  linarith

def Large : Prop :=
  ∀ x : ℝ, 1 ≤ x → 21.75 ≤ L x → H x / (210*L x) < ((hits x).card:ℝ)

theorem quantitative (hb : Buthe) (hL : Large) : Quantitative := by
  intro x hx hl
  rcases le_total (L x) 21.75 with h | h
  · have h₁ : 37 ≤ x := by
      have hp : 0 < x+1 := by linarith
      have h₂ := Real.exp_le_exp.mpr hl
      rw [L,Real.exp_log hp] at h₂
      have hu : (38:ℝ) ≤ Real.exp 14 := by
        rw [show (14:ℝ) = (↑(14:ℕ) : ℝ) * 1 by norm_num,Real.exp_nat_mul]
        exact le_trans (by norm_num : (38:ℝ) ≤ 2^14)
          (pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 14)
      linarith only [hu,h₂]
    exact quantitative_of_buthe hb h₁ (small_log_limit hx h)
  · exact hL x hx h

theorem existence (hb : Buthe) (hL : Large) : Existence := by
  intro x hx
  rcases lt_or_ge x 37 with h|h
  · exact tiny hx h
  apply nonempty_of_quantitative hx
  rcases le_total (L x) 21.75 with hl | hl
  · exact quantitative_of_buthe hb h (small_log_limit hx hl)
  · exact hL x hx hl

end Ptwo
