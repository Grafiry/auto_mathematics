import Ptwo.CellMassOdd

/-!
# Capacity of the two copies d and 2d

The local capacity comparison is isolated as a scalar inequality.
The bilinear case c = 0 and κ = 0 follows directly from the bounds
F(T₃,v) ≤ v and F(T₃,v) ≤ 2.
-/

noncomputable section
open Finset
namespace Ptwo.CellMass

variable {j : ℝ → ℝ} {a b c κ β R r y : ℝ} {d : ℕ} {S : Finset ℕ} {f : ℕ → ℝ → ℝ}

theorem T_three : eg * T 3 = 2 := by
  rw [T, below_three, prod_singleton, ← mul_assoc, mul_inv_cancel₀ eg_pos.ne', one_mul, factor]
  norm_num

theorem F_two (hj : Profile j) (v : ℝ) : F j (T 3) v ≤ 2 := by
  exact (mul_le_mul_of_nonneg_left (hj.cap _) (T_pos 3).le).trans_eq
    ((mul_comm _ _).trans T_three)

theorem capacity_zero (hj : Profile j) (hb : β ≤ 1) : Capacity j 0 0 β := by
  intro v hv
  refine (mul_le_of_le_one_left (F_nonneg hj (T_pos _) _) hb).trans ?_
  by_cases h : 0 ≤ v - Real.log 2
  · simpa [B,h,hv,one_add_one_eq_two] using F_two hj v
  · have hl : v ≤ 1 := by
      linarith only [h,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
    simpa [B,h,hv] using (F_le hj (T_pos 3) hv).trans hl

theorem B_nonneg (hc : 0 ≤ c) (u : ℝ) : 0 ≤ B c u := by
  unfold B; split <;> positivity

theorem B_mono (hc : 0 ≤ c) : Monotone (B c) := by
  intro u v huv
  by_cases h : 0 ≤ u
  · rw [B, B, ite_eq_left h, ite_eq_left (h.trans huv)]
    apply one_div_le_one_div_of_le (by positivity)
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by linarith only [huv])) hc)
  · rw [B, ite_eq_right h]
    exact B_nonneg hc v

def quota (c R : ℝ) (d : ℕ) := B c (Real.log R - Real.log d) / d.totient

theorem quota_nonneg (hc : 0 ≤ c) (R : ℝ) (d : ℕ) : 0 ≤ quota c R d :=
  div_nonneg (B_nonneg hc _) (Nat.cast_nonneg _)

theorem quota_eq (hd : 0 < d) (hdr : (d:ℝ) ≤ R) :
    quota c R d = 1 / ((d.totient:ℝ) * (1+c*((d:ℝ)/R)^3)) := by
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  have hr := hd'.trans_le hdr
  have he : Real.exp (-3*(Real.log R - Real.log d)) = ((d:ℝ)/R)^3 := by
    rw [show -3*(Real.log R - Real.log d) = (↑(3:ℕ):ℝ)*(Real.log d-Real.log R) by
      push_cast; ring, Real.exp_nat_mul, Real.exp_sub, Real.exp_log hd', Real.exp_log hr]
  rw [quota, B, ite_eq_left (sub_nonneg.mpr (Real.log_le_log hd' hdr)), he]
  rw [div_eq_mul_inv, one_div, one_div, mul_inv_rev]

theorem quota_one_pos (hc : 0 ≤ c) (hR : 1 ≤ R) : 0 < quota c R 1 := by
  rw [quota_eq (by decide : 0 < (1:ℕ)) (by simpa using hR)]
  have hr := zero_lt_one.trans_le hR
  rw [Nat.totient_one, Nat.cast_one]
  positivity

theorem quota_size (hr : 0 < R) (hq : 0 < quota c R d) : (d:ℝ) ≤ R := by
  by_contra! h
  have hlt := Real.log_lt_log hr h
  simp [quota, B, not_le.mpr (sub_neg.mpr hlt)] at hq

theorem pair_quota (hj : Profile j) (h : State j (below y) a r S f)
    (hc : 0 ≤ c) (hb : 0 < β) (hscale : lam*r + κ ≤ Real.log R)
    (hs : Capacity j c κ β) (hd : d ∈ S) :
    β * f d r ≤ quota c R d + quota c R (2*d) := by
  let v := r - Real.log d/lam
  have hd₀ := Nat.pos_of_ne_zero (h.sf d hd).ne_zero
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd₀
  have htot : (2*d).totient = d.totient := by
    rw [Nat.totient_mul (Nat.prime_two.coprime_iff_not_dvd.mpr (h.odd d hd)),
      Nat.totient_two, one_mul]
  have hle : β * f d r ≤ β*F j (T 3) v / d.totient := by
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (h.cap d hd r le_rfl) hb.le
  rcases le_total v 0 with hv|hv
  · rw [F_zero hj (T_pos _) hv, mul_zero, zero_div] at hle
    exact hle.trans (add_nonneg (quota_nonneg hc _ _) (quota_nonneg hc _ _))
  have hv' : v + κ ≤ Real.log R - Real.log d := by
    have he : lam*v = lam*r - Real.log d := by
      rw [show v = r-Real.log d/lam from rfl, mul_sub, mul_div_cancel₀ _ lam_pos.ne']
    linarith only [hscale,he,le_mul_of_one_le_left hv lam_ge_one]
  have h₂ : v + κ - Real.log 2 ≤ Real.log R - Real.log (2*d : ℕ) := by
    rw [Nat.cast_mul, Nat.cast_ofNat, Real.log_mul (by norm_num) hd'.ne']
    linarith only [hv']
  rw [quota,quota,htot,← add_div]
  exact hle.trans (div_le_div_of_nonneg_right
    ((hs v hv).trans (add_le_add (B_mono hc hv') (B_mono hc h₂))) (Nat.cast_nonneg _))

end Ptwo.CellMass
