import SqrtBound.Frame

noncomputable section
open Finset
namespace RootSieve.Frame
variable (s : Frame)

theorem r_le_T : s.R ≤ s.T := by
  apply le_trans _ (Real.rpow_one s.T).le
  apply Real.rpow_le_rpow_of_exponent_le s.T1.le
  unfold Exps.r; linarith only [s.p.hb, s.p.hg, s.p.hη]
theorem d_le_T : (s.D:ℝ) ≤ s.T := by
  rw [s.Dpow]
  apply le_trans _ (Real.rpow_one s.T).le
  exact Real.rpow_le_rpow_of_exponent_le s.T1.le
    (by linarith only [s.p.hg', s.p.hb, s.p.hη])
theorem h_le_T : s.H₀ ≤ s.T := by
  apply le_trans _ (Real.rpow_one s.T).le
  apply Real.rpow_le_rpow_of_exponent_le s.T1.le
  unfold Exps.h; linarith only [s.p.hb, s.p.hΔ, s.p.hη]
theorem k_le_T : (s.K:ℝ) ≤ s.T := by
  rw [s.Kpow]
  apply le_trans _ (Real.rpow_one s.T).le
  apply Real.rpow_le_rpow_of_exponent_le s.T1.le
  unfold Exps.κ; linarith only [s.p.hb, s.p.hΔ, s.p.hg, s.p.hσ, s.p.hη]
theorem c_le_T : s.C ≤ s.T := by
  apply le_trans _ (Real.rpow_one s.T).le
  apply Real.rpow_le_rpow_of_exponent_le s.T1.le
  unfold Exps.c; linarith only [s.p.hb, s.p.hg, s.p.hη]
theorem f_le_T_sq : s.F ≤ s.T^2 := by
  rw [← Real.rpow_two]
  apply Real.rpow_le_rpow_of_exponent_le s.T1.le
  unfold Exps.f Exps.t; linarith only [s.p.hη', s.p.hσ]
theorem f_le_m_sq : s.F ≤ (s.M:ℝ)^2 := by
  rw [s.Mpow, ← Real.rpow_mul_natCast s.Tpos.le]
  apply Real.rpow_le_rpow_of_exponent_le s.T1.le
  norm_num
  unfold Exps.f Exps.t
  linarith only [s.p.m_lower, s.p.hη, s.p.hσ]
theorem l_le_T_sq : s.L ≤ s.T^2 := by
  rw [s.L_eq]
  exact (div_le_self s.Fpos.le (show 1 ≤ (s.M:ℝ) by exact_mod_cast s.M1)).trans s.f_le_T_sq
theorem FK : (s.K:ℝ) ≤ s.F := by
  rw [s.Kpow]
  exact Real.rpow_le_rpow_of_exponent_le s.T1.le (by linarith only [s.p.f_large, s.p.hη])
theorem Q₁ (hv : 0 ≤ s.p.v) : 1 ≤ s.Q₀ :=
  Real.one_le_rpow s.T1.le (by linarith only [s.p.q_lower hv, s.p.hη])
theorem Q1 (hv : 0 ≤ s.p.v) : 1 ≤ s.Q := (Nat.one_le_floor_iff _).mpr (s.Q₁ hv)
theorem Qle : (s.Q:ℝ) ≤ s.Q₀ := Nat.floor_le s.qPos.le
theorem QK (hv : 0 ≤ s.p.v) : s.Q ≤ s.K := by
  have h : (s.Q:ℝ) ≤ s.K := by
    rw [s.Kpow]
    exact s.Qle.trans (Real.rpow_le_rpow_of_exponent_le s.T1.le
      (by linarith only [s.p.hard_q hv, s.p.hη]))
  exact_mod_cast h
theorem Qclose (hv : 0 ≤ s.p.v) : s.Q₀ ≤ 2*(s.Q:ℝ) := by
  have ha : 1 ≤ (s.Q:ℝ) := by exact_mod_cast s.Q1 hv
  have hb : s.Q₀ < (s.Q:ℝ)+1 := Nat.lt_floor_add_one _
  linarith
theorem RK (hv : 0 ≤ s.p.v) (he : 2 ≤ s.T^s.p.η) : 2*s.R ≤ s.K := by
  rw [s.Kpow, R]
  apply le_trans (mul_le_mul_of_nonneg_right he (Real.rpow_pos_of_pos s.Tpos _).le)
  rw [mul_comm, ← Real.rpow_add s.Tpos]
  exact Real.rpow_le_rpow_of_exponent_le s.T1.le (s.p.hard_r hv)
theorem cf : s.C*s.L ≤ s.F*s.Q₀ / s.K := by
  rw [C,L,F,Q₀,s.Kpow, ← Real.rpow_add s.Tpos, ← Real.rpow_add s.Tpos,
    ← Real.rpow_sub s.Tpos]
  apply Real.rpow_le_rpow_of_exponent_le s.T1.le
  have := s.p.A₁_pos
  unfold Exps.A₁ at this
  linarith only [this]
theorem k2 : (s.K:ℝ)^2 ≤ s.F*s.Q₀ := by
  rw [s.Kpow,F,Q₀, ← Real.rpow_mul_natCast s.Tpos.le, ← Real.rpow_add s.Tpos]
  apply Real.rpow_le_rpow_of_exponent_le s.T1.le
  norm_num
  have := s.p.A₂_neg
  unfold Exps.A₂ at this
  linarith only [this]

theorem pos_triple {u : Triple} (h : valid s.N s.D u) :
    1 ≤ u.1 ∧ 1 ≤ u.2.1 ∧ 1 ≤ u.2.2 ∧ 1 ≤ den u := by
  have hd := s.D1.trans h.1
  have hr := s.N1.trans (mem_Ico.mp h.2.2.1).1
  have hs := s.N1.trans (mem_Ico.mp h.2.2.2.1).1
  have hr' := (Nat.pos_of_mul_pos_left hr)
  have hs' := (Nat.pos_of_mul_pos_left hs)
  exact ⟨hd, hr', hs', Nat.mul_pos hr hs'⟩

theorem range_component {d r : ℕ} (hd : s.D ≤ d) (hd' : d < 4*s.D)
    (hr : d*r ∈ box s.N) : s.R/4 ≤ r ∧ (r:ℝ) ≤ 2*s.R := by
  rw [s.R_eq]
  have h₀ := s.Dpos
  have hl : (s.N:ℝ) ≤ 4*(s.D:ℝ)*r := by
    exact_mod_cast (mem_Ico.mp hr).1.trans (Nat.mul_le_mul_right r hd'.le)
  have hu : (s.D:ℝ)*r ≤ 2*s.N := by
    exact_mod_cast (Nat.mul_le_mul_right r hd).trans (mem_Ico.mp hr).2.le
  constructor <;> field_simp <;> linarith only [hl,hu]

theorem r_range {u : Triple} (h : valid s.N s.D u) :
    s.R/4 ≤ u.2.1 ∧ (u.2.1:ℝ) ≤ 2*s.R :=
  s.range_component h.1 h.2.1 h.2.2.1
theorem s_range {u : Triple} (h : valid s.N s.D u) :
    s.R/4 ≤ u.2.2 ∧ (u.2.2:ℝ) ≤ 2*s.R :=
  s.range_component h.1 h.2.1 h.2.2.2.1

theorem sr {u : Triple} (h : valid s.N s.D u) : u.2.2 ≤ 4*u.2.1 := by
  apply Nat.le_of_mul_le_mul_left _ (show 0 < u.1 from (s.pos_triple h).1)
  have h₁ := (mem_Ico.mp h.2.2.1).1
  have h₂ := (mem_Ico.mp h.2.2.2.1).2
  rw [mul_left_comm]
  omega

theorem den_range {u : Triple} (h : valid s.N s.D u) :
    s.C/4 ≤ den u ∧ (den u:ℝ) ≤ 4*s.C := by
  have hn : (s.N:ℝ) ≤ (u.1:ℝ)*u.2.1 := by exact_mod_cast (mem_Ico.mp h.2.2.1).1
  have hn' : (u.1:ℝ)*u.2.1 ≤ 2*(s.N:ℝ) := by exact_mod_cast (mem_Ico.mp h.2.2.1).2.le
  have ha := s.s_range h
  have hl := mul_le_mul hn ha.1 (by have := s.Rpos; positivity) (by positivity)
  have hu := mul_le_mul hn' ha.2 (by positivity) (by positivity)
  rw [s.C_DR, s.R_eq] at *
  unfold den
  push_cast
  constructor
  · apply le_trans _ hl
    have := s.Dpos
    field_simp; ring_nf; exact le_rfl
  · apply le_trans hu
    have := s.Dpos
    field_simp; ring_nf; exact le_rfl

theorem num_range {u : Triple} (h : valid s.N s.D u)
    {k : ℕ} (hk : k ∈ Icc s.K (4*s.K)) :
    (s.M:ℝ)*s.F/8 ≤ s.x*k/den u ∧ s.x*k/den u ≤ 32*s.M*s.F := by
  have hd : 0 < (den u:ℝ) := by exact_mod_cast (s.pos_triple h).2.2.2
  have hk₁ : (s.K:ℝ) ≤ k := by exact_mod_cast (mem_Icc.mp hk).1
  have hk₂ : (k:ℝ) ≤ 4*s.K := by exact_mod_cast (mem_Icc.mp hk).2
  have hC := s.Cpos
  have hM := s.Mpos
  have hx := s.xPos
  rw [s.F_eq]
  constructor
  · calc
      _ = s.T^2/2*s.K / (4*s.C) := by field_simp; ring
      _ ≤ _ := div_le_div₀ (by positivity) (mul_le_mul s.xlo hk₁ (by positivity) hx.le)
        hd (s.den_range h).2
  · calc
      _ ≤ 2*s.T^2*(4*s.K) / (s.C/4) := by
        exact div_le_div₀ (by positivity) (mul_le_mul s.xhi hk₂ (by positivity) (by positivity))
          (by positivity) (s.den_range h).1
      _ = _ := by field_simp; ring

theorem h_r {u : Triple} (h : valid s.N s.D u) :
    1 + (s.H:ℝ)/u.2.1 ≤ 5*s.W := by
  have hr : 0 < (u.2.1:ℝ) := by exact_mod_cast (s.pos_triple h).2.1
  have hR := s.Rpos
  have hu : (s.H:ℝ)/u.2.1 ≤ 4*(s.H₀/s.R) := by
    rw [show 4*(s.H₀/s.R) = s.H₀/(s.R/4) by ring]
    exact div_le_div₀ s.Hpos.le s.Hle (by positivity) (s.r_range h).1
  rw [s.W_eq]
  linarith only [hu, le_max_left (1:ℝ) (s.H₀/s.R), le_max_right (1:ℝ) (s.H₀/s.R)]
end RootSieve.Frame
