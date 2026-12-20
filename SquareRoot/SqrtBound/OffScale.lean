import SqrtBound.MeanDefs

/-!
# Power savings and elementary logarithm control on each frame

These inequalities are uniform even if the dual range is empty.
In particular the M/F component is charged to CKW, where cancellation
of g leaves a nonpositive −j in the exponent.
-/

noncomputable section
namespace RootSieve.Off

variable (s : Frame)

def scale := (s.M:ℝ)*s.N^2 * s.T^(-(s.p.η/4))
def loss := 2 + Real.log (2+s.F)
def logCost (η : ℝ) := 2 + 3/η

theorem scale_nonneg : 0 ≤ scale s := by
  unfold scale
  have := s.Tpos
  positivity

theorem scale_pow : scale s = s.T^(s.p.m + 2*s.p.b - s.p.η/4) := by
  rw [scale, s.Mpow, s.Npow, ← Real.rpow_mul_natCast s.Tpos.le,
    ← Real.rpow_add s.Tpos, ← Real.rpow_add s.Tpos]
  push_cast
  congr 1
  ring

theorem rough_le (hv : s.p.v < 0) : s.C*s.H₀^2 * Real.sqrt s.F ≤ scale s := by
  rw [scale_pow, Frame.C, Frame.H₀, Frame.F, Real.sqrt_eq_rpow,
    ← Real.rpow_mul s.Tpos.le, ← Real.rpow_mul_natCast s.Tpos.le,
    ← Real.rpow_add s.Tpos, ← Real.rpow_add s.Tpos]
  apply Real.rpow_le_rpow_of_exponent_le s.T1.le
  norm_num
  linarith only [s.p.rough_eq, s.p.easy hv]

theorem coarse_le : s.C*s.H₀^2 * s.T^s.p.η ≤ scale s := by
  rw [scale_pow, Frame.C, Frame.H₀, ← Real.rpow_mul_natCast s.Tpos.le,
    ← Real.rpow_add s.Tpos, ← Real.rpow_add s.Tpos]
  apply Real.rpow_le_rpow_of_exponent_le s.T1.le
  norm_num
  linarith only [s.p.rough_eq, s.p.error_weak, s.p.hη]

theorem short_le : s.C*s.K*s.W * ((s.M:ℝ)/s.F) ≤ scale s := by
  rw [scale_pow, Frame.C, s.Kpow, Frame.W, s.Mpow, Frame.F,
    ← Real.rpow_sub s.Tpos, ← Real.rpow_add s.Tpos,
    ← Real.rpow_add s.Tpos, ← Real.rpow_add s.Tpos]
  apply Real.rpow_le_rpow_of_exponent_le s.T1.le
  unfold Exps.c Exps.w
  linarith only [s.p.j_nonneg, s.p.f_large, s.p.hη]

theorem loss_nonneg : 0 ≤ loss s := by
  have hl := Real.log_nonneg (show 1 ≤ 2+s.F by linarith only [s.F1])
  unfold loss
  positivity

theorem logCost_pos {η : ℝ} (hη : 0 < η) : 0 < logCost η := by
  unfold logCost
  positivity

theorem log_le (hT : 2 ≤ s.T) : loss s ≤ logCost s.p.η * s.T^s.p.η := by
  have ht : 2 + s.F ≤ s.T^3 := by
    calc
      _ ≤ 2 + s.T^2 := add_le_add_right s.f_le_T_sq _
      _ ≤ _ := by nlinarith only [hT, mul_le_mul_of_nonneg_right hT (sq_nonneg s.T)]
  have hf := s.Fpos
  have hl := Real.log_le_log (by positivity) ht
  rw [Real.log_pow, Nat.cast_ofNat] at hl
  have hη := s.p.hη
  have hy := Real.one_le_rpow s.T1.le hη.le
  have h := Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hy)
  rw [Real.log_rpow s.Tpos] at h
  have h' : 3*Real.log s.T ≤ 3/s.p.η * s.T^s.p.η := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hη]
    linarith
  unfold loss logCost
  rw [add_mul]
  linarith only [hl,h',hy]

theorem coarse_loss_le (hT : 2 ≤ s.T) :
    s.C*s.H₀^2 * loss s ≤ logCost s.p.η * scale s := by
  have hc := s.Cpos
  calc
    _ ≤ s.C*s.H₀^2 * (logCost s.p.η * s.T^s.p.η) :=
      mul_le_mul_of_nonneg_left (log_le s hT) (by positivity)
    _ = logCost s.p.η * (s.C*s.H₀^2 * s.T^s.p.η) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (coarse_le s) (logCost_pos s.p.hη).le

theorem bError_le : bError s.M s.F ≤ loss s + (s.M:ℝ)/s.F := by
  have hf : s.F / (s.M:ℝ)^2 ≤ 1 :=
    (div_le_one (pow_pos s.Mpos 2)).mpr s.f_le_m_sq
  unfold bError loss
  linarith only [hf]

end RootSieve.Off
