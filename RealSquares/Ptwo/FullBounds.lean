import Ptwo.FullRemainder

/-! Uniform full-support estimates from the published cumulative input. -/

noncomputable section
open Real
namespace Ptwo.Full

variable {k c r C : ℝ}

theorem cubic_error (ha : Approx C) (hc : 0 ≤ c) (hc' : c ≤ 1.55) (hr : 0 ≤ r) :
    |F 3 c r - (r+C-log (1+c)/3)| ≤ cubicError c * decay r := by
  have he := master ha (by norm_num : (0:ℝ) < 3) hc hr
    (boundary_small ha (by norm_num) hc hr (by linarith))
  rw [mainTerm] at he
  have hd : 2*c^2/(11*(1+c)) = 2*(c^2/(11*(1+c))) := by ring
  have hi := cubic_integral hc hr
  rw [hd] at hi
  unfold cubicError
  linarith only [he,hi]

theorem cubic_tight (ha : RamareAkhilesh) (hc : 0 ≤ c) (hc' : c ≤ 1.55) (hr : 0 ≤ r) :
    r+1.33258227-log (1+c)/3 - cubicError c * exp (-r/2) ≤ F 3 c r ∧
    F 3 c r ≤ r+1.33258228-log (1+c)/3 + cubicError c * exp (-r/2) := by
  obtain ⟨C,h⟩ := approx_exists ha
  have he := cubic_error h hc hc' hr
  unfold decay at he
  constructor
  · linarith only [(abs_le.mp he).1,h.lo]
  · linarith only [(abs_le.mp he).2,h.hi]

theorem cubic (ha : RamareAkhilesh) (hc : 0 ≤ c) (hc' : c ≤ 1.55) (hr : 0 ≤ r) :
    r+1.33258227-log (1+c)/3 - 5 * exp (-r/2) ≤ F 3 c r ∧
    F 3 c r ≤ r+1.33258228-log (1+c)/3 + 5 * exp (-r/2) := by
  obtain ⟨hl,hu⟩ := cubic_tight ha hc hc' hr
  have he := mul_le_mul_of_nonneg_right (cubicError_le hc hc') (exp_nonneg (-r/2))
  exact ⟨(sub_le_sub_left he _).trans hl, hu.trans (add_le_add le_rfl he)⟩

theorem half_error (ha : Approx C) (hc : 0 ≤ c) (hr : 0 ≤ r) :
    |F (1/2) c r - (r+C-2*log (1+c))| ≤ (4+2*c*(1+r)) * decay r := by
  have hk : (0:ℝ) < 1/2 := by norm_num
  have he : arg (1/2) c r 0 / (1/2) = 2*c * decay r := by
    rw [arg,decay,show 1/2*((0:ℝ)-r) = -r/2 by ring]
    ring
  have h₀ : 0 ≤ 2*c * decay r := mul_nonneg (by positivity) (decay_pos _).le
  have hp := boundary ha hk hc r h₀ (by
    rw [he]
    exact le_add_of_nonneg_left (mul_nonneg (by norm_num) (loss_nonneg hc _ _ _)))
  have h := master ha hk hc hr hp
  rw [mainTerm,show log (1+c)/(1/2) = 2*log (1+c) by ring] at h
  linarith only [h,half_integral hc hr]

theorem half (ha : RamareAkhilesh) (hc : 0 ≤ c) (hr : 0 ≤ r) :
    r+1.33258227-2*log (1+c) - (4+2*c*(1+r)) * exp (-r/2) ≤ F (1/2) c r ∧
    F (1/2) c r ≤ r+1.33258228-2*log (1+c) + (4+2*c*(1+r)) * exp (-r/2) := by
  obtain ⟨C,h⟩ := approx_exists ha
  have he := half_error h hc hr
  unfold decay at he
  constructor
  · linarith only [(abs_le.mp he).1,h.lo]
  · linarith only [(abs_le.mp he).2,h.hi]

theorem plain (ha : RamareAkhilesh) (k : ℝ) (hr : 0 ≤ r) :
    r+1.33258227 - 4 * exp (-r/2) ≤ F k 0 r ∧
      F k 0 r ≤ r+1.33258228 + 4 * exp (-r/2) := by
  obtain ⟨C,h⟩ := approx_exists ha
  have he := h.bound r hr
  have hi : F k 0 r = raw (exp r) := by simp [F,Gram.G,weight,kernel,raw,support]
  rw [hi]
  unfold decay at he
  constructor
  · linarith only [(abs_le.mp he).1,h.lo]
  · linarith only [(abs_le.mp he).2,h.hi]

end Ptwo.Full
