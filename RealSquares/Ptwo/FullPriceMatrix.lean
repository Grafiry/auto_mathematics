import Ptwo.FullPriceGeometry

/-! Entrywise domination of the exact full-support Gram form. -/

noncomputable section
open Real Finset Ptwo.Fixed
namespace Ptwo.FullPrice.Model

variable (s : Model) {q v : ℕ}

theorem log_correction (hq : q ∈ s.Q) :
    (log q + s.cup) / ((q:ℝ)-1) ≤ (2*T s.Z+2)/(s.Z-1) := by
  have hz := s.zpos
  have hq₀ := s.qpos hq
  have hq₁ := sub_pos.mpr (prime_gt (s.prime hq))
  have hz₁ := sub_pos.mpr s.z1
  have hδ := log_le_sub_one_of_pos (div_pos hq₀ hz)
  rw [log_div hq₀.ne' hz.ne'] at hδ
  have hdiff : log q - log s.Z ≤ ((q:ℝ)-s.Z)/(s.Z-1) := by
    have he : (q:ℝ)/s.Z - 1 = ((q:ℝ)-s.Z)/s.Z := by field_simp
    exact hδ.trans (he.trans_le (div_le_div_of_nonneg_left (sub_nonneg.mpr (s.zle hq))
      hz₁ (by linarith)))
  have h₁ : 1 ≤ log s.Z + s.cup := by
    linarith only [s.reg.basic.2.2.2.2,Real.log_nonneg s.z1.le]
  calc
    _ ≤ (log s.Z + s.cup)/(s.Z-1) := by
      rw [div_le_div_iff₀ hq₁ hz₁]
      have hl := (le_div_iff₀ hz₁).mp hdiff
      linarith only [hl,mul_le_mul_of_nonneg_right h₁ (sub_nonneg.mpr (s.zle hq))]
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ hz₁.le
      linarith only [(High.open_log s.rs s.ax (by linarith only [s.z37] : 2 < s.Z)).1,
        s.reg.2.1, T_pos s.Z]

theorem J_estimate (hq : q ∈ s.Q) :
    Full.J s.k s.c s.r q ≤ s.r - log q + s.cup + (2*T s.Z+2)/(s.Z-1) := by
  obtain ⟨_,hk,hc,_⟩ := s.reg.basic
  have h₁ := (Full.regime_shift s.ram s.reg s.r3 (sub_nonneg.mpr (s.log_le hq))).2
  have h₂ : s.r-2*log q ≤ Full.F s.k s.c (s.r-2*log q) := by
    rcases le_total 0 (s.r-2*log q) with h|h
    · exact (Full.regime_shift s.ram s.reg s.r3 h).1
    · exact h.trans (Full.F_nonneg _ _ hc)
  refine (Full.J_upper hk hc (s.prime hq) s.r).trans (add_le_add h₁ ?_)
  exact (div_le_div_of_nonneg_right (by linarith only [h₁,h₂] :
      Full.F s.k s.c (s.r-log q) - Full.F s.k s.c (s.r-2*log q) ≤ log q + s.cup)
    (sub_pos.mpr (prime_gt (s.prime hq))).le).trans (s.log_correction hq)

theorem U_eq (hq : q ∈ s.Q) :
    s.U q = s.sigma - right q + s.sigma*value s.R.a1 := by
  rw [U, s.h_sq hq, mul_add, mul_sub, mul_one, mul_div_cancel₀ _ s.sigma_pos.ne']

theorem U_budget :
    s.cup-s.cv+(2*T s.Z+2)/(s.Z-1)+s.err+0.0002 ≤ s.sigma * value s.R.a1 := by
  have h := (div_le_iff₀ s.sigma_pos).mp s.cover.a1
  unfold err
  linarith only [h]

theorem U_upper (hq : q ∈ s.Q) : Full.J s.k s.c s.r q ≤ s.U q := by
  have h := s.U_budget
  rw [s.U_eq hq]
  have hs : s.sigma = s.r+s.cv := rfl
  linarith only [h, hs, s.J_estimate hq, s.right_log hq]

theorem U_lower (hq : q ∈ s.Q) : s.sigma - log q ≤ s.U q := by
  have h := s.U_budget
  rw [s.U_eq hq]
  have he := div_nonneg (by have := T_pos s.Z; positivity : 0 ≤ 2*T s.Z+2)
    (sub_pos.mpr s.z1).le
  linarith only [h,he,s.reg.basic.2.2.2.1,s.reg.basic.2.2.2.2,s.right_log hq]

theorem U_pos (hq : q ∈ s.Q) : 0 < s.U q := by
  have hs : s.sigma = s.r+s.cv := rfl
  linarith only [s.U_lower hq,s.log_le hq,hs,s.reg.1]

theorem V_nonneg (q v : ℕ) : 0 ≤ s.V q v := le_max_right _ _

theorem V_bound (hq : q ∈ s.Q) (hv : v ∈ s.Q) (hne : q ≠ v) :
    s.V q v ≤ Full.Hpair s.k s.c s.r q v := by
  obtain ⟨_,hk,hc,_⟩ := s.reg.basic
  refine le_trans ?_ (Full.Hpair_lower hk hc (s.prime hq) (s.prime hv) hne s.r)
  unfold V
  apply max_le _ (Full.F_nonneg _ _ hc)
  rcases le_total 0 (s.r-log q-log v) with h|h
  · exact (Full.regime_shift s.ram s.reg s.r3 h).1
  · exact h.trans (Full.F_nonneg _ _ hc)

theorem V_budget (hq : q ∈ s.Q) (hv : v ∈ s.Q) :
    s.V q v ≤ s.U q * s.U v * (1/s.sigma) := by
  have h₁ : s.sigma = s.r+s.cv := rfl
  have hpos := s.sigma_pos
  have hq' := s.U_pos hq
  have hv' := s.U_pos hv
  rw [V,mul_one_div]
  refine max_le ?_ (by positivity)
  rw [le_div_iff₀ hpos]
  have hl : 0 ≤ s.sigma - log v := by linarith only [h₁,s.reg.1,s.log_le hv]
  refine le_trans ?_ (mul_le_mul (s.U_lower hq) (s.U_lower hv) hl hq'.le)
  nlinarith only [mul_nonneg (s.log_nonneg hq) (s.log_nonneg hv),
    mul_le_mul_of_nonneg_right (by linarith only [h₁,s.reg.1] : s.r ≤ s.sigma) hpos.le]

theorem row_data : Row.Data (Full.support s.r) s.Q (Full.weight s.k s.c s.r)
    (1/s.sigma) s.U s.V := by
  obtain ⟨hr,_,hc,_⟩ := s.reg.basic
  exact ⟨Full.gram_data s.k hc hr (fun _ h => s.prime h),
    one_div_le_one_div_of_le s.sigma_pos (Full.regime_price s.ram s.reg),
    fun _ h => s.U_pos h, fun _ h => s.U_upper h,
    fun _ hq _ hv hne => s.V_bound hq hv hne,fun q _ v _ => s.V_nonneg q v,
    fun q _ v _ => by unfold V; rw [sub_right_comm],
    fun _ hq _ hv => s.V_budget hq hv⟩

end Ptwo.FullPrice.Model
