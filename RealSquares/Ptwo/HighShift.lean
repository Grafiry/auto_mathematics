import Ptwo.HighHead

/-! The prime approximation error and the two shift errors used in the
inner pricing rectangle. -/
noncomputable section
open Real
namespace Ptwo.High
open Fixed

lemma divUp_bound (n : ℕ) {d : ℕ} (hd : 0 < d) : value n/d ≤ value (divUp n d) := by
  unfold value
  rw [div_right_comm]
  exact div_le_div_of_nonneg_right (le_ceil n hd) scale_pos.le

variable {s : Scene} {x Z : ℝ} {b : Band} {u : Bool} {o : Offer}

lemma inverse_Z (h : Applies s x Z) : 1/Z ≤ value (divUp S s.pmin) := by
  have hp : 0 < s.pmin := lt_of_lt_of_le (by norm_num) h.zp
  refine le_trans ?_ (divUp_bound _ hp)
  rw [value_S]
  exact one_div_le_one_div_of_le (by positivity) h.pmin

lemma prime_err (h : Applies s x Z) :
    2/Real.sqrt Z + 0.0002 ≤ value (primeErr s) := by
  have hp : 0 < s.pmin := lt_of_lt_of_le (by norm_num) h.zp
  have hs : 0 < sqrtL (s.pmin*S) :=
    Nat.sqrt_pos.mpr (Nat.mul_pos (Nat.mul_pos hp S_pos) S_pos)
  have he : value (sqrtL (s.pmin*S)) ≤ Real.sqrt Z := by
    refine (sqrtL_le _).trans (Real.sqrt_le_sqrt ?_)
    rw [value_natmul,value_S,mul_one]
    exact h.pmin
  rw [primeErr,value_add,show value 2000000 = 0.0002 by norm_num [value,S]]
  apply add_le_add_left
  refine le_trans ?_ (le_divU _ hs)
  rw [value_natmul,value_S,Nat.cast_ofNat,mul_one]
  exact div_le_div_of_nonneg_left (by norm_num) (pos hs) he

lemma quotient_Z (h : Applies s x Z) {n : ℕ} {v : ℝ} (hv : v ≤ value n) :
    v/(Z-1) ≤ value (divUp n (s.pmin-1)) := by
  have hp : 1 < s.pmin := lt_of_lt_of_le (by norm_num) h.zp
  have hd : 0 < s.pmin-1 := Nat.sub_pos_of_lt hp
  refine le_trans ?_ (divUp_bound _ hd)
  refine div_le_div₀ (nonneg _) hv (by positivity) ?_
  rw [Nat.cast_sub hp.le,Nat.cast_one]
  exact sub_le_sub h.pmin le_rfl

lemma active_false_empty (hrs : Rosser23) (hax : AxlerProduct) (h : Applies s x Z)
    (he : Encloses x b u o) (hr : Z ≤ Real.exp o.r) : emptyBand s b = false := by
  have hl := h.lpos
  have hd := (open_log hrs hax (show 2 < Z by linarith [h.z37])).2
  have hu := (Real.log_le_iff_le_exp h.zpos).mpr hr
  have hm := (mul_le_mul (prime_err h) h.h_upper (by positivity)
    (nonneg _)).trans (le_mulU _ _)
  have hep : (2/Real.sqrt Z + 0.0002)/L x ≤ value (mulU (primeErr s) s.h1) :=
    (by rw [div_eq_mul_one_div]; exact hm)
  have h1 : 2*value s.a0 ≤ value b.yh + value b.gh + 2 * value (mulU (primeErr s) s.h1) := by
    apply le_of_mul_le_mul_right _ hl
    linarith only [hd,hu,(le_div_iff₀ hl).mp h.a_lower,(div_le_iff₀ hl).mp he.yh,
      (div_le_iff₀ hl).mp he.gh,(div_le_iff₀ hl).mp hep]
  have h2 : 7*value s.h0 ≤ value b.yh + value b.gh := by
    apply le_of_mul_le_mul_right _ hl
    linarith only [(le_div_iff₀ hl).mp h.h_lower,(div_le_iff₀ hl).mp he.yh,
      (div_le_iff₀ hl).mp he.gh,active_radius h hr]
  have h1' : 2*s.a0 ≤ b.yh+b.gh+2*mulU (primeErr s) s.h1 := by
    apply value_le.mp
    rw [value_natmul,value_add,value_add,value_natmul,Nat.cast_ofNat]
    exact h1
  have h2' : 7*s.h0 ≤ b.yh+b.gh := by
    apply value_le.mp
    rw [value_natmul,value_add,Nat.cast_ofNat]
    exact h2
  simp [emptyBand,not_lt.mpr h1',not_lt.mpr h2']

lemma rel_upper (h : Applies s x Z) (he : Encloses x b u o)
    (hr : Z ≤ Real.exp o.r) (hs : 0 < sigmaLo s b u) {a : ℝ} {v : ℕ}
    (hv : a/L x ≤ value v) :
    a/(o.r+shift o u) ≤ value (divU v (sigmaLo s b u)) := by
  have hl := h.lpos
  refine le_trans ?_ (le_divU _ hs)
  rw [← div_div_div_cancel_right₀ hl.ne']
  exact div_le_div₀ (nonneg _) hv (pos hs) (sigma_bounds h he hr).1

lemma shift₁ (h : Applies s x Z) (he : Encloses x b u o)
    (hr : Z ≤ Real.exp o.r) (hs : 0 < sigmaLo s b u) :
    (upper u-shift o u+(2*T Z+2)/(Z-1)+2/Real.sqrt Z+0.0004)/(o.r+shift o u) ≤
      value (box s b u).a1 := by
  have hl := h.lpos
  have hu := shift_le_upper o u
  have hc : upper u-shift o u+2/Real.sqrt Z+0.0004 ≤
      value (upperC u-cvLo s b u+primeErr s+2000000) := by
    rw [value_add,value_add,value_sub_max,← upper_code,
      show value 2000000 = 0.0002 by norm_num [value,S]]
    linarith only [active_lower h he hr,prime_err h,
      le_max_left (upper u - value (cvLo s b u)) 0]
  have hq : (2*(T Z/L x)+2*(1/L x))/(Z-1) ≤
      value (divUp (2*s.a1+2*s.h1) (s.pmin-1)) := by
    apply quotient_Z h
    rw [value_add,value_natmul,value_natmul,Nat.cast_ofNat]
    linarith only [h.a_upper,h.h_upper]
  have hd := (mul_le_mul hc h.h_upper (by positivity) (nonneg _)).trans (le_mulU _ _)
  unfold box
  dsimp only
  apply rel_upper h he hr hs
  rw [value_add]
  exact le_trans (le_of_eq (by ring)) (add_le_add hd hq)

lemma shift₂ (h : Applies s x Z) (he : Encloses x b u o)
    (hr : Z ≤ Real.exp o.r) (hs : 0 < sigmaLo s b u) :
    (shift o u+0.0004)/(o.r+shift o u) ≤ value (box s b u).a2 := by
  have hl := h.lpos
  have hc : shift o u + 0.0004 ≤ value (cvHi u+4000000) := by
    rw [value_add,show value 4000000 = 0.0004 by norm_num [value,S]]
    exact add_le_add_left (shift_upper o u) _
  unfold box
  dsimp only
  apply rel_upper h he hr hs
  rw [div_eq_mul_one_div]
  exact (mul_le_mul hc h.h_upper (by positivity) (nonneg _)).trans (le_mulU _ _)

end Ptwo.High
