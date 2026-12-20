import SqrtBound.MeanDefs
import SqrtBound.Aggregate

/-! Exact normalizations and the final power savings. -/
noncomputable section
open Filter Finset
namespace RootSieve
namespace Frame
variable (s : Frame)

def target := Real.sqrt s.F * (s.N:ℝ)^2

lemma target_sq : s.target^2 = s.T^(s.p.f + 4*s.p.b) := by
  rw [target,mul_pow,Real.sq_sqrt s.Fpos.le,s.Npow,F,← pow_mul,
    ← Real.rpow_mul_natCast s.Tpos.le,← Real.rpow_add s.Tpos]
  norm_num
  congr 1
  ring

lemma first_scale :
    ((s.C*s.L)*s.K*s.W)^2/s.Q₀ ≤ s.target^2 * s.T^(-s.p.η) := by
  rw [s.target_sq, C,L,s.Kpow,W,Q₀,← Real.rpow_add s.Tpos,← Real.rpow_add s.Tpos,
    ← Real.rpow_add s.Tpos,← Real.rpow_mul_natCast s.Tpos.le,← Real.rpow_sub s.Tpos,
    ← Real.rpow_add s.Tpos]
  apply Real.rpow_le_rpow_of_exponent_le s.T1.le
  norm_num
  linarith only [s.p.main_eq,s.p.first]

lemma second_scale :
    (s.C*s.L)*s.K*s.W^2*s.radical ≤ s.target^2 * s.T^(-s.p.η) := by
  rw [s.target_sq, radical, C,L,s.Kpow,W,ρ,F,Q₀]
  simp only [Real.sqrt_eq_rpow, ← Real.rpow_add s.Tpos, ← Real.rpow_mul_natCast s.Tpos.le,
    ← Real.rpow_mul s.Tpos.le]
  apply Real.rpow_le_rpow_of_exponent_le s.T1.le
  norm_num
  have hh := s.p.second
  unfold Exps.A₁ at hh
  linarith only [s.p.main_eq, hh, s.p.hη]

lemma pass_to_mean {Z ε δ : ℝ} (hε : 11*ε ≤ s.p.η - 2*δ) (hY : 2 ≤ s.T^ε)
    (h : Z^2 ≤ (s.T^ε)^10 *
      (((s.C*s.L)*s.K*s.W)^2 / s.Q₀ + (s.C*s.L)*s.K*s.W^2*s.radical)) :
    Z ≤ s.target * s.T^(-δ) := by
  have ht := s.Tpos
  have hn : 0 ≤ s.target := by unfold target; positivity
  apply le_of_sq_le_sq _ (by positivity)
  apply h.trans
  calc
    _ ≤ (s.T^ε)^10 * (2 * (s.target^2 * s.T^(-s.p.η))) := by
      rw [two_mul]
      exact mul_le_mul_of_nonneg_left (add_le_add s.first_scale s.second_scale) (by positivity)
    _ ≤ (s.T^ε)^10 * (s.T^ε * (s.target^2 * s.T^(-s.p.η))) := by gcongr
    _ ≤ _ := by
      rw [s.target_sq,mul_pow,s.target_sq]
      simp only [← Real.rpow_mul_natCast ht.le, ← Real.rpow_add ht]
      apply Real.rpow_le_rpow_of_exponent_le s.T1.le
      norm_num
      linarith only [hε]
end Frame

private lemma log_eventually {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, 1+Real.log (8*T) ≤ T^ε := by
  have hε' : 0 < ε/2 := by positivity
  filter_upwards [eventually_ge_atTop (8:ℝ),
    (tendsto_rpow_atTop hε').eventually (eventually_ge_atTop (1+4/ε))] with T hT hh
  have ht : 0 < T := by linarith
  have he := Real.one_le_rpow (show 1 ≤ T by linarith) hε'.le
  have hf := Real.log_le_sub_one_of_pos (zero_lt_one.trans_le he)
  rw [Real.log_rpow ht] at hf
  have h : 2*Real.log T ≤ 4/ε*T^(ε/2) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hε]
    linarith only [hf]
  have hl : Real.log (8*T) ≤ 2*Real.log T := by
    rw [← Nat.cast_ofNat (R := ℝ) (n := 2), ← Real.log_pow]
    exact Real.log_le_log (by positivity) (by nlinarith)
  calc
    _ ≤ (1+4/ε)*T^(ε/2) := by rw [add_mul]; linarith only [he,hl,h]
    _ ≤ T^(ε/2)*T^(ε/2) := mul_le_mul_of_nonneg_right hh (by positivity)
    _ = _ := by rw [← Real.rpow_add ht,add_halves]

theorem meanBound_of_double (hRS : DoubleLargeSieve) : MeanBound := by
  obtain ⟨D,hD,hs⟩ := double_norm hRS
  intro η hη _ δ _ hδ
  let ε := (η-2*δ)/11
  have hε : 0 < ε := by unfold ε; linarith only [hδ]
  filter_upwards [eventually_ge_atTop (4:ℝ),
    (tendsto_rpow_atTop hε).eventually (eventually_ge_atTop D),
    (tendsto_rpow_atTop hε).eventually (eventually_ge_atTop (2^36)),
    divBudget_eventually hε, (tendsto_rpow_atTop hη).eventually (eventually_ge_atTop 2),
    log_eventually hε] with T hT hDY hY hd he hl
  intro s ht hη' hv A hA I hi a ha
  subst T
  have hεs : 11*ε ≤ s.p.η - 2*δ := by rw [hη']; unfold ε; linarith
  rw [← hη'] at he
  exact s.pass_to_mean hεs ((by norm_num : (2:ℝ) ≤ 2^36).trans hY)
    (s.aggregate hD hs hA hi ha hT hDY hY hd he hl hv)

end RootSieve
