import Ptwo.TrigRam

/-! Cubic envelope for a whole denominator, with the exact factor removing
non-coprime harmonics. The special case d = a = 1 gives the total mass. -/
noncomputable section
open Filter Finset MeasureTheory Real
open scoped BigOperators Topology ComplexConjugate
namespace Ptwo.Trig

def Cubic (H a R C : ℝ) : Prop :=
  ∀ u : ℝ, H / (a * R^2) ≤ u → u^3 * |hat u| ≤ C

lemma cubic_global {h a R : ℝ} (hh : 0 < h) (ha : 0 < a) (hr : 0 < R) :
    Cubic h a R 0.08 :=
  fun _ hu ↦ hat_cubic_pos ((div_pos hh (by positivity)).trans_le hu)

lemma cubic_tight {h a R : ℝ} (ha : 0 < a) (hr : 0 < R) (ht : R^2 ≤ h/a) :
    Cubic h a R (1/(6*π)) := by
  intro u hu
  apply hat_large
  apply le_trans _ hu
  rw [one_le_div (by positivity),mul_comm]
  exact (le_div_iff₀ ha).mp ht

lemma freq_bound {x R C : ℝ} (hx : 1 ≤ x) {a d : ℕ} (ha : 0 < a) (hd : 0 < d)
    (_hr : 0 < R) (hdr : (d:ℝ) ≤ R^2) (hc : Cubic (H x) a R C) (n : ℕ) :
    ‖freq x a d n‖ ≤ C * ((a:ℝ)*d/H x)^3 * sieve d (fun n ↦ 1/(n:ℝ)^3) n := by
  by_cases hn : n = 0
  · simp [freq,sieve,hn]
  by_cases hdn : d.Coprime n
  · have hh := H_pos hx
    have hn' : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    have hn1 : (1:ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
    have hi : H x / ((a:ℝ)*R^2) ≤ H x * (n / ((a:ℝ)*d)) := by
      calc
        _ = H x * (1 / ((a:ℝ)*R^2)) := by ring
        _ ≤ _ := by gcongr
    rw [freq,ite_eq_left ⟨hdn,hn⟩,norm_mode,sieve,ite_eq_left hdn]
    apply (mul_le_mul_iff_right₀
      (show 0 < (H x * (n / ((a:ℝ)*d)))^3 by positivity)).mp
    exact (hc _ hi).trans_eq (by field_simp)
  · simp [freq,sieve,hdn]

theorem avg_ram_bound {x R C : ℝ} (hx : 1 ≤ x) {a d : ℕ} (ha : 0 < a)
    (hd : Squarefree d) (hr : 0 < R) (hdr : (d:ℝ) ≤ R^2)
    (hc : Cubic (H x) a R C) :
    |avg x a (ram d) - diag d| ≤
      2*C*zeta 3*((a:ℝ)/H x)^3 * ((d:ℝ)^3 * density d) := by
  have hd' := Nat.pos_of_ne_zero hd.ne_zero
  have hs := (summable_freq hx ha hd').norm
  have hr' := sieve_summable d summable_cube
  have hsum : ‖waveSum x a d‖ ≤
      C*((a:ℝ)*d/H x)^3 * (zeta 3 * density d) := by
    refine (norm_tsum_le_tsum_norm hs).trans ?_
    rw [← reduced_cube d hd, reduced, ← tsum_mul_left]
    exact hs.tsum_le_tsum (freq_bound hx ha hd' hr hdr hc) (hr'.mul_left _)
  rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sub,avg_ram_exact hx ha hd,
    add_sub_cancel_left,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_sign,one_mul]
  refine (norm_add_le _ _).trans ?_
  rw [RCLike.norm_conj]
  exact (add_le_add hsum hsum).trans_eq (by ring)

end Ptwo.Trig

namespace Ptwo
open Trig

theorem massBound : MassBound := by
  intro x hx
  have hh := Trig.H_pos hx
  have hc : Cubic (H x) (1:ℕ) 1 0.08 := cubic_global hh (by norm_num) (by norm_num)
  have he := avg_ram_bound hx (d := 1) (by norm_num : 0 < (1:ℕ)) squarefree_one
    (by norm_num : (0:ℝ) < 1) (by norm_num) hc
  simp only [avg,ram_one,mul_one,one_dvd,filter_true,Nat.cast_one,Trig.diag,↓reduceIte,
    density,Nat.primeFactors_one,prod_empty,one_pow,one_div,inv_mul_eq_div] at he
  have hstrict : 2*0.08*zeta 3*((H x)⁻¹)^3 < 0.2/(H x)^3 := by
    rw [inv_pow,← div_eq_mul_inv]
    apply (div_lt_div_iff_of_pos_right (by positivity)).mpr
    linarith [zeta_three]
  linarith [(abs_le.mp he).1]

end Ptwo
