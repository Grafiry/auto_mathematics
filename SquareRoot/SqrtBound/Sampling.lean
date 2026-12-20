import SqrtBound.Collision
import SqrtBound.Phase

/-! Application of the double large sieve to the restricted outer list,
retaining the common twist produced by the Mellin inversion. -/
noncomputable section
open Finset
namespace RootSieve.Frame

variable (s : Frame) {A : Finset Triple} {I : Finset ℕ} {a : ℕ → ℂ} {q : ℕ}
  {D Y : ℝ}

def corrMass (A : Finset Triple) (I : Finset ℕ) (a : ℕ → ℂ) (q : ℕ) : ℝ :=
  ∑ z ∈ s.eligibleSet A q ×ˢ dual s.L,
    ‖corr I (twistRoot s.x (den z.1) z.2 a) q‖

lemma corr_square (hD : 1 ≤ D) (hs : DoubleNormBound D)
    (hA : s.Good A) (hi : I ⊆ Icc s.K (4*s.K)) (ha : UnitCoeffs a)
    (hT : 4 ≤ s.T) (hY : 1 ≤ Y) (hd : DivBudget s.T Y)
    (hq : 1 ≤ q) (hq' : (q:ℝ) ≤ s.T) :
    s.corrMass A I a q ^ 2 ≤
      D * s.freq q *
      (2^23 * Y^5 * s.ρ * (s.C*s.L) * (1+s.C*s.L/s.freq q)) *
      (512*s.K*(1+s.K/s.freq q)) := by
  classical
  have hV : ∀ z ∈ s.eligibleSet A q ×ˢ dual s.L, valid s.N s.D z.1 :=
    fun z hz => hA _ (mem_filter.mp (mem_product.mp hz).1).1
  have hB := s.freq_pos hq
  have hc := hs _ _ (s.eligibleSet A q ×ˢ dual s.L) (overlap I q) (corrCoef a q) s.y
    (s.g q) (s.freq q) (fun k _ => corrCoef_unit ha q k)
    (fun z hz => s.y_range (hV z hz) (mem_product.mp hz).2)
    (fun k hk => s.g_le hi hk) (s.freq_one hq)
  have he : s.corrMass A I a q =
      ∑ z ∈ s.eligibleSet A q ×ˢ dual s.L, ‖∑ k ∈ overlap I q,
        corrCoef a q k * wave (s.freq q * s.y z * s.g q k)‖ := by
    exact sum_congr rfl fun z hz => congrArg norm (s.corr_eq (hV z hz) hq z.2 a I)
  rw [he]
  have := zero_lt_one.trans_le hD
  apply hc.trans
  exact mul_le_mul (mul_le_mul_of_nonneg_left (s.close_eligible hT hd hA hB hY hq hq')
      (by positivity)) (s.close_inner hi q hB) (by positivity)
    (by have := s.Cpos; have := s.Lpos; have := s.ρpos
        have := zero_lt_one.trans_le hY; positivity)

private lemma combine {C L ρ K F Q q B : ℝ} (hD : 1 ≤ D) (hDY : D ≤ Y)
    (hY : 2^36 ≤ Y) (hC : 0 < C) (hL : 0 < L) (hr : 0 < ρ)
    (hK : 0 < K) (hF : 0 < F) (_hQ : 0 < Q) (hq : 0 < q)
    (hqQ : q ≤ Q) (hB : 0 < B) (hB₁ : F*q/K ≤ B) (hB₂ : B ≤ 4*F*q/K)
    (hCL : C*L ≤ F*Q/K) (hKF : K^2 ≤ F*Q) :
    D * B * (2^23*Y^5*ρ*(C*L)*(1+C*L/B)) * (512*K*(1+K/B)) ≤
      Y^8 * (ρ * (C*L) * F * Q) * (Q/q) := by
  have hD₀ := zero_lt_one.trans_le hD
  have hY₁ := hD.trans hDY
  have hY₀ := zero_lt_one.trans_le hY₁
  have h₁ : (B + C*L)*K ≤ 5*F*Q := by

    have hb' := (le_div_iff₀ hK).mp hB₂
    have hc := (le_div_iff₀ hK).mp hCL
    nlinarith only [hb',hc, mul_le_mul_of_nonneg_left hqQ hF.le]
  have h₂ : 1+K/B ≤ 2*(Q/q) := by
    have hu : K/B ≤ Q/q := by
      calc
        _ ≤ K/(F*q/K) := div_le_div_of_nonneg_left hK.le (by positivity) hB₁
        _ ≤ _ := by field_simp; nlinarith only [hKF]
    linarith only [hu, (one_le_div hq).mpr hqQ]
  have h₃ : D * 2^23 * Y^5 * 512 * 5 * 2 ≤ Y^8 := by
    calc
      _ = (2^23*512*5*2)*D*Y^5 := by ring
      _ ≤ Y*Y*Y^5 := by
        have hn : (2:ℝ)^23*512*5*2 ≤ Y := (by norm_num : (2:ℝ)^23*512*5*2 ≤ 2^36).trans hY
        gcongr
      _ = Y^7 := by ring
      _ ≤ _ := pow_le_pow_right₀ hY₁ (by decide)
  calc
    _ = D*2^23*Y^5*512 * ρ * (C*L) * ((B+C*L)*K) * (1+K/B) := by field_simp
    _ ≤ D*2^23*Y^5*512 * ρ * (C*L) * (5*F*Q) * (2*(Q/q)) := by gcongr
    _ = (D*2^23*Y^5*512*5*2) * (ρ*(C*L)*F*Q) * (Q/q) := by ring
    _ ≤ _ := by gcongr

def radical := Real.sqrt (s.ρ*(s.C*s.L)*s.F*s.Q₀)

lemma corr_bound (hD : 1 ≤ D) (hs : DoubleNormBound D)
    (hA : s.Good A) (hi : I ⊆ Icc s.K (4*s.K)) (ha : UnitCoeffs a)
    (hT : 4 ≤ s.T) (hDY : D ≤ Y) (hY : 2^36 ≤ Y) (hd : DivBudget s.T Y)
    (hv : 0 ≤ s.p.v) (hq : q ∈ Icc 1 s.Q) :
    s.corrMass A I a q ≤ Y^4 * s.radical * (Real.sqrt s.Q₀ / Real.sqrt q) := by
  obtain ⟨hq,hq'⟩ := mem_Icc.mp hq
  have ht : (q:ℝ) ≤ s.T := (Nat.cast_le.mpr (hq'.trans (s.QK hv))).trans s.k_le_T
  have h₁ := s.corr_square hD hs hA hi ha hT (hD.trans hDY) hd hq ht
  have h₂ := combine hD hDY hY s.Cpos s.Lpos s.ρpos s.Kpos s.Fpos s.qPos
    (show 0 < (q:ℝ) by positivity) ((Nat.cast_le.mpr hq').trans s.Qle)
    (s.freq_pos hq) (s.freq_range hq).1 (s.freq_range hq).2 s.cf s.k2
  apply (Real.le_sqrt_of_sq_le (h₁.trans h₂)).trans_eq
  have hρ := s.ρpos
  have hC := s.Cpos
  have hL := s.Lpos
  have hF := s.Fpos
  have hQ := s.qPos
  rw [Real.sqrt_mul (by positivity),Real.sqrt_mul (by positivity),
    Real.sqrt_div hQ.le,show Y^8 = (Y^4)^2 by ring, Real.sqrt_sq (by positivity),radical]

end RootSieve.Frame
