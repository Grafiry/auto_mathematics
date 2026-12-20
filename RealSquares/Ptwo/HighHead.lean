import Ptwo.HighCV

/-! Directed fixed-point enclosures of the elementary head and its
normalizing mass. Dependency between numerator and denominator is
retained by separating the gain from the gap. -/
noncomputable section
namespace Ptwo.High
open Fixed

lemma lower_two (a : ℕ) : value (a/2) ≤ value a / 2 := by
  have h := mono (Nat.div_mul_le_self a 2)
  rw [mul_comm,value_natmul,Nat.cast_ofNat] at h
  linarith
lemma upper_two (a : ℕ) : value a / 2 ≤ value ((a+1)/2) := by
  have h := mono (show a ≤ 2*((a+1)/2) by omega)
  rw [value_natmul,Nat.cast_ofNat] at h
  linarith

variable {s : Scene} {x Z : ℝ} {b : Band} {u : Bool} {o : Offer}

lemma Encloses.gain_pos (h : Applies s x Z) (he : Encloses x b u o) :
    0 ≤ 2*o.r-o.gap := by
  have ht := (le_div_iff₀ h.lpos).mp he.gl
  exact le_trans (mul_nonneg (nonneg _) h.lpos.le) ht

lemma Encloses.sigma_pos (he : Encloses x b u o) :
    0 < o.r+shift o u := add_pos_of_nonneg_of_pos he.rc.1 (shift_pos _ _)

lemma sigma_bounds (h : Applies s x Z) (he : Encloses x b u o)
    (hr : Z ≤ Real.exp o.r) :
    value (sigmaLo s b u) ≤ (o.r+shift o u)/L x ∧
      (o.r+shift o u)/L x ≤ value (sigmaHi s b u) := by
  have hl := h.lpos
  have h1 := (mulL_le (cvLo s b u) s.h0).trans
    (mul_le_mul (active_lower h he hr) h.h_lower (nonneg _) (shift_pos o u).le)
  have h2 := (mul_le_mul (shift_upper o u) h.h_upper (by positivity) (nonneg _)).trans
    (le_mulU _ _)
  have hlow := lower_two (b.yl+b.gl)
  have hhigh := upper_two (b.yh+b.gh)
  rw [value_add] at hlow hhigh
  rw [sigmaLo,sigmaHi,value_add,value_add ((b.yh+b.gh+1)/2)]
  have hid : (o.r+shift o u)/L x = (o.gap/L x + (2*o.r-o.gap)/L x)/2 +
      shift o u*(1/L x) := by ring
  rw [hid]
  exact ⟨add_le_add (hlow.trans (by gcongr <;> [exact he.yl;exact he.gl])) h1,
    add_le_add ((by gcongr <;> [exact he.yh; exact he.gh] :
      (o.gap/L x + (2*o.r-o.gap)/L x)/2 ≤ (value b.yh +value b.gh)/2).trans hhigh) h2⟩

lemma ratio_le_baseline (h : Applies s x Z) (he : Encloses x b u o)
    {cl : ℕ} (hc : value cl ≤ shift o u) :
    o.gap/(o.r+shift o u) ≤ value (baseline s b cl) := by
  have hl := h.lpos
  have hg := he.positive
  have h1 := (mulL_le cl s.h0).trans
    (mul_le_mul hc h.h_lower (nonneg _) (shift_pos o u).le)
  have hhi := (div_le_iff₀ hl).mp he.yh
  have hy : 0 < value b.yh := (div_pos hg hl).trans_le he.yh
  have hy' : 0 < b.yh := value_lt.mp (by rwa [value_zero])
  have hb : 0 < b.yh+b.gl+2*mulL cl s.h0 := by omega
  refine le_trans ?_ (le_divU _ hb)
  have hden := pos hb
  rw [div_le_div_iff₀ he.sigma_pos hden,value_add,value_add b.yh,
    value_natmul,value_natmul,Nat.cast_ofNat]
  have ht : (value b.gl+2*value (mulL cl s.h0))*L x ≤ 2*o.r-o.gap+2*shift o u := by
    have hs : value (mulL cl s.h0) ≤ shift o u / L x := h1.trans_eq (by ring)
    linarith only [(le_div_iff₀ hl).mp he.gl,(le_div_iff₀ hl).mp hs]
  apply le_of_mul_le_mul_right _ hl
  linarith only [mul_le_mul_of_nonneg_left ht hg.le,
    mul_le_mul_of_nonneg_right hhi (add_nonneg (he.gain_pos h)
      (show 0 ≤ 2 * shift o u by have := shift_pos o u;positivity))]

lemma ratio_lower (h : Applies s x Z) (he : Encloses x b u o) :
    value (divL (2*b.yl) (b.yl+b.gh+2*mulU (cvHi u) s.h1)) ≤
      o.gap / (o.r+shift o u) := by
  have hl := h.lpos
  have hg := he.positive
  have hcv := shift_pos o u
  have h1 := (mul_le_mul (shift_upper o u) h.h_upper (by positivity) (nonneg _)).trans
    (le_mulU _ _)
  have hmul : 0 < value (mulU (cvHi u) s.h1) :=
    (mul_pos hcv (one_div_pos.mpr hl)).trans_le h1
  have hm : 0 < mulU (cvHi u) s.h1 := value_lt.mp (by rwa [value_zero])
  have hb : 0 < b.yl+b.gh+2*mulU (cvHi u) s.h1 := by omega
  refine (divL_le _ hb).trans ?_
  rw [div_le_div_iff₀ (pos hb) he.sigma_pos,value_add,value_add b.yl,
    value_natmul,value_natmul,Nat.cast_ofNat]
  have ht : 2*o.r-o.gap+2*shift o u ≤ (value b.gh+2*value (mulU (cvHi u) s.h1))*L x := by
    have hs : shift o u / L x ≤ value (mulU (cvHi u) s.h1) := by
      rw [show shift o u / L x = shift o u*(1/L x) by ring]
      exact h1
    linarith only [(div_le_iff₀ hl).mp he.gh,(div_le_iff₀ hl).mp hs]
  apply le_of_mul_le_mul_right _ hl
  linarith only [mul_le_mul_of_nonneg_left ht hg.le,
    mul_le_mul_of_nonneg_right ((le_div_iff₀ hl).mp he.yl) (add_nonneg (he.gain_pos h)
      (show 0 ≤ 2 * shift o u by positivity))]

end Ptwo.High
