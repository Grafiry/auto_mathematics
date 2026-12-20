import Ptwo.DickPoly

/-! Propagation of the defect by the mean-value theorem. -/
noncomputable section
open Set
namespace Ptwo.DickTable

def err (j : ℝ → ℝ) (i : ℕ) (t : ℝ) :=
  2^58 * j (((i:ℝ)+t)/512) - poly (raw i) t

def ratio (j : ℝ → ℝ) (i : ℕ) (t : ℝ) := err j i t / ((i:ℝ)+t)
def drift (j : ℝ → ℝ) (i : ℕ) (t : ℝ) :=
  - (err j (i-512) t + ((i+t)*dp (raw i) t - poly (raw i) t + poly (raw (i-512)) t)) /
    ((i:ℝ)+t)^2

variable {ρ : ℝ → ℝ} (h : Dickman ρ)
include h

lemma dRatio {i : ℕ} (hi : 512 ≤ i) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (ratio (cumulative ρ) i) (drift (cumulative ρ) i t) t := by
  have hh : 512 ≤ (i:ℝ) := by exact_mod_cast hi
  have hd : 0 < (i:ℝ)+t := by linarith
  have hx : 0 < ((i:ℝ)+t)/512 := by positivity
  have hid := (hasDerivAt_id' t).const_add (i:ℝ)
  have hj := (h.jder hx).comp t (hid.div_const 512)
  have he := ((hj.const_mul (2^58:ℝ)).sub (dpoly (raw i) t)).div hid hd.ne'
  convert! he using 1
  simp only [drift,err, Pi.sub_apply,Function.comp_apply, Nat.cast_sub hi, Nat.cast_ofNat]
  rw [show ((i:ℝ)-512+t)/512 = ((i:ℝ)+t)/512-1 by ring]
  have hren := h.jrenew hx
  apply congrArg (fun z : ℝ => z / ((i:ℝ)+t)^2)
  linarith only [hren]

lemma uniform_error {i : ℕ} (hi' : i < 8192) :
    ∀ t ∈ Icc (0:ℝ) 1, |err (cumulative ρ) i t| ≤ 1*((i:ℝ)+t)^2 := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro t ht
    by_cases hi : i < 512
    · have hi₀ : (i:ℝ) ≤ 511 := by exact_mod_cast (show i ≤ 511 by omega)
      have hx : ((i:ℝ)+t)/512 ∈ Icc (0:ℝ) 1 :=
        ⟨by have := ht.1; positivity, by linarith [ht.2]⟩
      rw [err,h.jone hx.1 hx.2,checked_first hi,sub_self,abs_zero]
      positivity
    have hi : 512 ≤ i := not_lt.mp hi
    have hs : 512 ≤ (i:ℝ) := by exact_mod_cast hi
    have hi₀ : 0 < (i:ℝ) := by linarith
    obtain ⟨hjoint,hR⟩ := checked_step hi hi'
    have hb : |ratio (cumulative ρ) i 0| ≤ 1*i := by
      rw [ratio,add_zero,abs_div,abs_of_pos hi₀,div_le_iff₀ hi₀]
      have hz := ih (i-1) (by omega) (by omega) 1 (by simp)
      have hm : (((i-1:ℕ):ℝ)+1) = i := by rw [Nat.cast_sub (by omega),Nat.cast_one]; ring
      rw [err,hm] at hz
      rw [err,add_zero,hjoint]
      exact hz.trans_eq (by ring)
    have hD : ∀ u ∈ Icc (0:ℝ) 1, ‖drift (cumulative ρ) i u‖ ≤ 1 := by
      intro u hu
      have hu' : 0 < (i:ℝ)+u := by linarith [hu.1]
      have hf := ih (i-512) (by omega) (by omega) u hu
      rw [Nat.cast_sub hi,Nat.cast_ofNat] at hf
      rw [drift,Real.norm_eq_abs,abs_div,abs_neg,abs_of_nonneg (sq_nonneg ((i:ℝ)+u)),
        div_le_iff₀ (by positivity)]
      exact (abs_add_le _ _).trans ((add_le_add hf (hR _ hu)).trans
        (by linarith only [hs,hu.1]))
    have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := ratio (cumulative ρ) i) (f' := drift (cumulative ρ) i)
      (fun u hu => (dRatio h hi hu.1).hasDerivWithinAt) hD (convex_Icc (0:ℝ) 1)
      (left_mem_Icc.mpr zero_le_one) ht
    rw [Real.norm_eq_abs,Real.norm_eq_abs, sub_zero,abs_of_nonneg ht.1] at hmv
    have hi₂ : |ratio (cumulative ρ) i t| ≤ 1*((i:ℝ)+t) := by
      exact (abs_sub_le (ratio (cumulative ρ) i t) (ratio (cumulative ρ) i 0) 0
        |>.trans (by simp only [sub_zero]; linarith only [hmv,hb])) |>.trans' (by simp)
    have hu' : 0 < (i:ℝ)+t := by linarith [ht.1]
    rw [ratio,abs_div,abs_of_pos hu',div_le_iff₀ hu'] at hi₂
    exact hi₂.trans_eq (by ring)

theorem enclosure {i : ℕ} (hi : i < 8192) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    |cumulative ρ (((i:ℝ)+t)/512) - poly (raw i) t / 2^58| ≤ 0.00000006 := by
  have hu : (i:ℝ)+t ≤ 8192 := by
    have : (i:ℝ) ≤ 8191 := by exact_mod_cast (show i ≤ 8191 by omega)
    linarith [ht.2]
  have hl : 0 ≤ (i:ℝ)+t := by have := ht.1; positivity
  have hₐ := (uniform_error h hi t ht).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl hu 2) (by norm_num))
  rw [err,abs_sub_le_iff] at hₐ
  rw [abs_sub_le_iff]
  constructor <;> linarith only [hₐ.1,hₐ.2]
end Ptwo.DickTable
