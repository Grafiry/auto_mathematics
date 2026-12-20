import Ptwo.HighShift

/-! The normalized square-root coordinate of each constrained prime is
enclosed by the computed interval, even near the upper truncation. -/
noncomputable section
open Real
namespace Ptwo.High
open Fixed FullPrice

variable {s : Scene} {x Z : ℝ} {b : Band} {u : Bool} {o : Offer}

lemma left_root (h : Applies s x Z) (he : Encloses x b u o)
    (hr : Z ≤ Real.exp o.r) (hs : 0 < sigmaHi s b u) :
    value (box s b u).lo ≤ Real.sqrt (T Z/(o.r+shift o u)) := by
  have hl := h.lpos
  have hS := he.sigma_pos
  unfold box
  dsimp only
  rw [value_min]
  refine (min_le_right _ _).trans ((sqrtL_le _).trans (Real.sqrt_le_sqrt ?_))
  refine (divL_le _ hs).trans ?_
  rw [← div_div_div_cancel_right₀ (a:=T Z) (b:=o.r+shift o u) hl.ne']
  exact div_le_div₀ (div_pos (T_pos _) hl).le h.a_lower (div_pos hS hl)
    (sigma_bounds h he hr).2

private def endRatio (Z cv r : ℝ) :=
  min 1 ((r+2/Real.sqrt Z+0.0002+T Z/(Z-1))/(r+cv))

private def trim (s : Scene) (b : Band) (u : Bool) :=
  mulL (cvLo s b u-primeErr s) s.h0 - divUp s.a1 (s.pmin-1)

private lemma trim_le (h : Applies s x Z) (he : Encloses x b u o)
    (hr : Z ≤ Real.exp o.r) :
    value (trim s b u) ≤ (1-endRatio Z (shift o u) o.r) * value (sigmaHi s b u) := by
  let v := endRatio Z (shift o u) o.r
  have hv : v ≤ 1 := min_le_left _ _
  have hn : 0 ≤ 1-v := sub_nonneg.mpr hv
  have hl := h.lpos
  have hS := he.sigma_pos
  have hup := (sigma_bounds h he hr).2
  have h₀ : 0 ≤ (1-v) * value (sigmaHi s b u) := mul_nonneg hn (nonneg _)
  unfold trim
  by_cases hcmp : primeErr s ≤ cvLo s b u
  · have hdiff : value (cvLo s b u - primeErr s) ≤
        shift o u - (2/Real.sqrt Z + 0.0002) := by
      rw [value_sub hcmp]
      exact sub_le_sub (active_lower h he hr) (prime_err h)
    have hdiff' := (mulL_le _ _).trans (mul_le_mul hdiff h.h_lower (nonneg _)
      ((nonneg _).trans hdiff))
    have hd := quotient_Z h h.a_upper
    have h₁ : v*(o.r+shift o u) ≤ o.r+2/Real.sqrt Z+0.0002+T Z/(Z-1) :=
      (le_div_iff₀ hS).mp (min_le_right _ _)
    rw [value_sub_max]
    refine max_le ?_ h₀
    refine (sub_le_sub hdiff' hd).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hup hn)
    rw [show (shift o u-(2/Real.sqrt Z+0.0002))*(1/L x) - T Z/L x/(Z-1) =
      (shift o u-(2/Real.sqrt Z+0.0002)-T Z/(Z-1))/L x by ring,
      ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith only [h₁]) hl.le
  · rw [Nat.sub_eq_zero_of_le (not_le.mp hcmp).le]
    simpa only [mulL,zero_mul,Nat.zero_div,Nat.zero_sub,value_zero] using h₀

lemma right_root (h : Applies s x Z) (he : Encloses x b u o)
    (hr : Z ≤ Real.exp o.r) (hs : 0 < sigmaHi s b u) :
    Real.sqrt (min 1 ((o.r+2/Real.sqrt Z+0.0002+T Z/(Z-1))/(o.r+shift o u))) ≤
      value (box s b u).hi := by
  let v := endRatio Z (shift o u) o.r
  have hv : v ≤ 1 := min_le_left _ _
  have ht := (divL_le (trim s b u) hs).trans
    ((div_le_iff₀ (pos hs)).mpr (trim_le h he hr))
  have he' : v ≤ value (S-divL (trim s b u) (sigmaHi s b u)) := by
    rw [value_sub_max,value_S]
    exact le_max_of_le_left (by change value _ ≤ 1-v at ht;linarith)
  unfold box
  dsimp only
  rw [value_max]
  apply le_max_of_le_right
  rw [value_min,value_S]
  exact le_min (Real.sqrt_le_iff.mpr ⟨zero_le_one,by rw [one_pow];exact hv⟩)
    ((Real.sqrt_le_sqrt he').trans (le_sqrtU _))

theorem covers (h : Applies s x Z) (he : Encloses x b u o)
    (hr : Z ≤ Real.exp o.r) (hs : 0 < sigmaLo s b u) (ht : 0 < sigmaHi s b u) :
    Covers (box s b u) Z o.r o.gap (shift o u) (upper u) where
  cv0 := (code_pos s b u).trans (active_lower h he hr)
  alphaLo := (sqrtL_le _).trans (Real.sqrt_le_sqrt (ratio_lower h he))
  alphaHi := (Real.sqrt_le_sqrt
    (ratio_le_baseline h he (active_lower h he hr))).trans (le_sqrtU _)
  iz := inverse_Z h
  a1 := shift₁ h he hr hs
  a2 := shift₂ h he hr hs
  lo := left_root h he hr ht
  hi := right_root h he hr ht

end Ptwo.High
