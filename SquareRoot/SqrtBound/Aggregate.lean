import SqrtBound.Average
import SqrtBound.Mask

/-! Cauchy over the outer list, with the improved count only in the correlations. -/
noncomputable section
open Finset Classical
namespace RootSieve.Frame

variable (s : Frame) {A : Finset Triple} {I : Finset ℕ} {a : ℕ → ℂ} {D Y : ℝ}

def rowNorm (I : Finset ℕ) (a : ℕ → ℂ) (z : Label) : ℝ :=
  ‖∑ k ∈ I, (mult s.H z.1.2.1 z.1.2.2 k : ℂ) * twistRoot s.x (den z.1) z.2 a k‖

def rows (A : Finset Triple) := A ×ˢ dual s.L

lemma card_rows (hA : s.Good A) : ((s.rows A).card:ℝ) ≤ 2048*(s.C*s.L) := by
  rw [rows,card_product,Nat.cast_mul]
  have := s.Cpos
  apply (mul_le_mul (s.card_triples hA) (dual_card s.Lpos.le) (by positivity)
    (by positivity)).trans_eq
  ring

lemma log_le {u : Triple} (hv : valid s.N s.D u) (hlog : 1+Real.log (8*s.T) ≤ Y) :
    1 + Real.log (2 + s.H + s.K + u.2.1 + (u.2.2:ℝ)) ≤ Y := by
  apply le_trans _ hlog
  apply add_le_add_right
  apply Real.log_le_log (by positivity)
  linarith only [s.Hle,s.h_le_T,s.k_le_T,(s.r_range hv).2,(s.s_range hv).2,s.r_le_T,s.T1]

lemma row_bound {z : Label} (hu : valid s.N s.D z.1)
    (hi : I ⊆ Icc s.K (4*s.K)) (ha : UnitCoeffs a)
    (he : 2 ≤ s.T^s.p.η) (hY : 2^36 ≤ Y) (hlog : 1+Real.log (8*s.T) ≤ Y)
    (hv : 0 ≤ s.p.v) :
    (s.rowNorm I a z)^2 ≤
      25*Y^5*s.W^2*((s.K:ℝ)^2 / s.Q + (s.K:ℝ)/s.Q * s.corrs I a z) := by
  obtain ⟨_,hr,hs,_⟩ := s.pos_triple hu
  have hrK : z.1.2.1 ≤ s.K := by
    exact_mod_cast ((s.r_range hu).2.trans (s.RK hv he))
  have hh : UnitCoeffs (twistRoot s.x (den z.1) z.2 a) := by
    intro k
    simpa only [twistRoot,norm_mul,norm_wave,mul_one] using
      (show ‖twistRoot s.x (den z.1) z.2 a k‖ ≤ 1 by simp [twistRoot,ha k])
  obtain ⟨E⟩ := Mask.expansion_exists hr (s.sr hu) hu.2.2.2.2 s.H s.K
  have h := Mask.of_expansion E s.H1 (s.Q1 hv) (s.QK hv) hr hrK hu.2.2.2.2 hi hh
  apply h.trans
  apply mul_le_mul_of_nonneg_right _ (by have := s.corrs_nonneg I a z; change 0 ≤
    (s.K:ℝ)^2 / s.Q + (s.K:ℝ)/s.Q * s.corrs I a z; positivity)
  have h₀ : 0 ≤ 1 + Real.log (2 + s.H + s.K + z.1.2.1 + (z.1.2.2:ℝ)) :=
    add_nonneg zero_le_one (Real.log_nonneg (by
      linarith [Nat.cast_nonneg (α := ℝ) s.H,Nat.cast_nonneg (α := ℝ) s.K,
        Nat.cast_nonneg (α := ℝ) z.1.2.1,Nat.cast_nonneg (α := ℝ) z.1.2.2]))
  have ht : 16875 ≤ Y := (by norm_num : (16875:ℝ) ≤ 2^36).trans hY
  have hy : 0 < Y := lt_of_lt_of_le (by norm_num) ht
  have h₁ := s.log_le hu hlog
  have h₂ := s.h_r hu
  calc
    _ ≤ Y * Y^4 * (5*s.W)^2 := by gcongr
    _ = _ := by ring

private lemma aggregate_algebra {N K Q R P W G J : ℝ}
    (hY : 2^36 ≤ Y) (hN : 0 ≤ N) (hK : 0 < K) (hQ : 0 < Q) (hR : 0 < R)
    (hP : 0 < P) (hG : 0 ≤ G) (hJ : 0 ≤ J)
    (hn : N ≤ 2048*P) (hq : R ≤ 2*Q) (hj : J ≤ 4*Y^4*G*Q) :
    N*(25*Y^5*W^2*(N*(K^2/Q) + K/Q*J)) ≤
      Y^10*((P*K*W)^2/R + P*K*W^2*G) := by
  have hy : 1 ≤ Y := (by norm_num : (1:ℝ) ≤ 2^36).trans hY
  have hy₀ := zero_lt_one.trans_le hy
  have ha : K^2/Q ≤ 2*K^2/R := by
    rw [div_le_div_iff₀ hQ hR]
    nlinarith only [mul_le_mul_of_nonneg_left hq (sq_nonneg K)]
  have hc₁ : 2048*25*2048*2*Y^5 ≤ Y^10 := by
    have h : (2048:ℝ)*25*2048*2 ≤ Y := (by norm_num : (2048:ℝ)*25*2048*2 ≤ 2^36).trans hY
    refine (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ Y^5)).trans ?_
    rw [← pow_succ']
    exact pow_le_pow_right₀ hy (by decide)
  have hc₂ : 2048*25*4*Y^9 ≤ Y^10 := by
    have h : (2048:ℝ)*25*4 ≤ Y := (by norm_num : (2048:ℝ)*25*4 ≤ 2^36).trans hY
    rw [pow_succ' Y 9]
    exact mul_le_mul_of_nonneg_right h (by positivity)
  calc
    _ ≤ 2048*P*(25*Y^5*W^2*(2048*P*(2*K^2/R) + K/Q*(4*Y^4*G*Q))) := by gcongr
    _ = (2048*25*2048*2*Y^5)*((P*K*W)^2/R) + (2048*25*4*Y^9)*(P*K*W^2*G) := by
      field_simp
    _ ≤ Y^10*((P*K*W)^2/R) + Y^10*(P*K*W^2*G) := by gcongr
    _ = _ := by ring

lemma aggregate (hD : 1 ≤ D) (hs : DoubleNormBound D)
    (hA : s.Good A) (hi : I ⊆ Icc s.K (4*s.K)) (ha : UnitCoeffs a)
    (hT : 4 ≤ s.T) (hDY : D ≤ Y) (hY : 2^36 ≤ Y) (hd : DivBudget s.T Y)
    (he : 2 ≤ s.T^s.p.η) (hlog : 1+Real.log (8*s.T) ≤ Y)
    (hv : 0 ≤ s.p.v) :
    (rootMean s.H s.x s.L A I a)^2 ≤
      Y^10*(((s.C*s.L)*s.K*s.W)^2/s.Q₀ + (s.C*s.L)*s.K*s.W^2*s.radical) := by
  have hcs := sum_mul_sq_le_sq_mul_sq (s.rows A) (fun _ => (1:ℝ)) (s.rowNorm I a)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at hcs
  have h₁ := sum_le_sum (s := s.rows A) (fun z hz =>
    s.row_bound (z := z) (hA z.1 (mem_product.mp hz).1) hi ha he hY hlog hv)
  rw [← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum] at h₁
  apply hcs.trans
  apply (mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ ((s.rows A).card:ℝ))).trans
  exact aggregate_algebra hY (Nat.cast_nonneg _) s.Kpos (by exact_mod_cast s.Q1 hv)
    s.qPos (mul_pos s.Cpos s.Lpos) s.radical_nonneg
    (sum_nonneg fun z _ => s.corrs_nonneg I a z) (s.card_rows hA) (s.Qclose hv)
    (s.corrs_bound hD hs hA hi ha hT hDY hY hd hv)

end RootSieve.Frame
