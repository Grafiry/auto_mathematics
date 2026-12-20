import Ptwo.TrigBasic

/-! An elementary first-difference estimate with explicit constant.
On one strip the reciprocal of a phase increment has constant real part
and monotone imaginary part. -/
noncomputable section
open Real Finset
open scoped BigOperators ComplexConjugate
namespace Ptwo.Bil
open Trig

lemma wave_nat (q : ℕ) : wave q = 1 := by
  rw [wave, show ((↑(2*π*q):ℂ)*Complex.I) = q*(2*(π:ℂ)*Complex.I) by push_cast; ring]
  exact Complex.exp_nat_mul_two_pi_mul_I q

def cotan (t : ℝ) := Real.cos (π*t) / Real.sin (π*t)
def invPhase (t : ℝ) : ℂ := (1 - (cotan t : ℂ)*Complex.I)/2

lemma sin_strip {t δ : ℝ} (hδ : 0 < δ) (ht : δ ≤ t) (ht' : t ≤ 1-δ) :
    2*δ ≤ Real.sin (π*t) := by
  have hp := pi_pos
  have auxiliary {u : ℝ} (hu : δ ≤ u) (hu' : u ≤ 1/2) :
      2*δ ≤ Real.sin (π*u) := by
    have hu0 := hδ.trans_le hu
    have h := Real.mul_le_sin (show 0 ≤ π*u by positivity)
      (show π*u ≤ π/2 by nlinarith)
    exact le_trans (by nlinarith : 2*δ ≤ 2*u)
      ((show 2*u = 2/π*(π*u) by field_simp).trans_le h)
  rcases le_total t (1/2) with h|h
  · exact auxiliary ht h
  · rw [← Real.sin_pi_sub (π*t),show π-π*t = π*(1-t) by ring]
    exact auxiliary (by linarith) (by linarith)

lemma cotan_bound {t δ : ℝ} (hδ : 0 < δ) (ht : δ ≤ t) (ht' : t ≤ 1-δ) :
    |cotan t| ≤ 1/(2*δ) := by
  have h := sin_strip hδ ht ht'
  rw [cotan,abs_div,abs_of_pos ((by positivity : 0 < 2*δ).trans_le h)]
  exact div_le_div₀ zero_le_one (Real.abs_cos_le_one _) (by positivity) h

lemma cotan_anti {x y δ : ℝ} (hδ : 0 < δ) (hx : δ ≤ x) (hy : y ≤ 1-δ)
    (h : x ≤ y) : cotan y ≤ cotan x := by
  have h₁ := (by positivity : 0 < 2*δ).trans_le (sin_strip hδ hx (h.trans hy))
  have h₂ := (by positivity : 0 < 2*δ).trans_le (sin_strip hδ (hx.trans h) hy)
  rw [cotan,cotan,div_le_div_iff₀ h₂ h₁]
  have hp := pi_pos
  have hs := Real.sin_nonneg_of_nonneg_of_le_pi (show 0 ≤ π*y-π*x by nlinarith)
    (by nlinarith)
  rw [Real.sin_sub] at hs
  linarith

private lemma wave_fact (t : ℝ) :
    1-wave (-t) = 2 * (Real.sin (π*t):ℂ) *
      ((Real.sin (π*t):ℂ)+(Real.cos (π*t):ℂ)*Complex.I) := by
  rw [wave,show 2*π*(-t) = -(2*(π*t)) by ring,Complex.exp_mul_I,
    ← Complex.ofReal_cos,← Complex.ofReal_sin,Real.cos_neg,Real.sin_neg,Real.sin_two_mul,
    Real.cos_two_mul]
  have h := congrArg Complex.ofReal (Real.sin_sq_add_cos_sq (π*t))
  push_cast at h ⊢
  linear_combination -2*h

lemma inverse_phase {t : ℝ} (ht : 0 < Real.sin (π*t)) :
    invPhase t * (1-wave (-t)) = 1 := by
  rw [invPhase,cotan,Complex.ofReal_div,wave_fact]
  let s : ℂ := Real.sin (π*t)
  let c : ℂ := Real.cos (π*t)
  have hs : s ≠ 0 := by unfold s; exact_mod_cast ht.ne'
  have he : s^2+c^2 = 1 := by
    unfold s c
    exact_mod_cast Real.sin_sq_add_cos_sq (π*t)
  change (1-c/s*Complex.I)/2 * (2*s*(s+c*Complex.I)) = 1
  field_simp
  linear_combination he - c^2*Complex.I_sq

lemma inv_bound {t δ : ℝ} (hδ : 0 < δ) (ht : δ ≤ t) (ht' : t ≤ 1-δ) :
    ‖invPhase t‖ ≤ 1/2 + 1/(4*δ) := by
  rw [invPhase,norm_div,Complex.norm_ofNat]
  have h := norm_sub_le (1:ℂ) ((cotan t:ℂ)*Complex.I)
  rw [norm_one,norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_I,mul_one] at h
  have he : (1:ℝ)/(4*δ) = 1/(2*δ)/2 := by ring
  rw [he]
  linarith [cotan_bound hδ ht ht']

lemma inv_variation {x y δ : ℝ} (hδ : 0 < δ) (hx : δ ≤ x) (hy : y ≤ 1-δ)
    (h : x ≤ y) :
    ‖invPhase x - invPhase y‖ = (cotan x - cotan y)/2 := by
  have hL := sub_nonneg.mpr (cotan_anti hδ hx hy h)
  rw [show invPhase x - invPhase y =
       -((↑(cotan x-cotan y):ℂ)*Complex.I)/2 by unfold invPhase; push_cast;ring,
    norm_div,norm_neg,norm_mul,Complex.norm_of_nonneg hL,Complex.norm_I,mul_one,Complex.norm_ofNat]

private lemma telescope (z : ℕ → ℂ) (t : ℕ → ℝ) {a b : ℕ} {δ : ℝ}
    (hδ : 0 < δ) (hab : a ≤ b)
    (hz : ∀ n, ‖z n‖ = 1)
    (he : ∀ n ∈ Icc a b, z (n+1) = z n * wave (-(t n)))
    (ht : ∀ n ∈ Icc a b, δ ≤ t n ∧ t n ≤ 1-δ)
    (hm : ∀ n, a ≤ n → n < b → t (n+1) ≤ t n) :
    ‖(∑ n ∈ Icc a b, z n) + invPhase (t b)*z (b+1)‖ ≤
      1/2 + 1/(4*δ) + (cotan (t b) - cotan (t a))/2 := by
  have hstep : ∀ n ∈ Icc a b, z n + invPhase (t n)*z (n+1) = invPhase (t n)*z n := by
    intro n hn
    have h := sin_strip hδ (ht n hn).1 (ht n hn).2
    have hp := inverse_phase ((by positivity : 0 < 2*δ).trans_le h)
    rw [he n hn]
    linear_combination -z n * hp
  have aux : ∀ m, a ≤ m → m ≤ b →
      ‖(∑ n ∈ Icc a m, z n) + invPhase (t m)*z (m+1)‖ ≤
        1/2 + 1/(4*δ) + (cotan (t m)-cotan (t a))/2 := by
    intro m ham
    induction m,ham using Nat.le_induction with
    | base =>
      intro _
      have ha : a ∈ Icc a b := mem_Icc.mpr ⟨le_rfl,hab⟩
      rw [Icc_self,sum_singleton,hstep a ha,norm_mul,hz,mul_one,sub_self,zero_div,add_zero]
      exact inv_bound hδ (ht a ha).1 (ht a ha).2
    | succ n hn ih =>
      intro hnb
      have hi : n ∈ Icc a b := mem_Icc.mpr (by omega)
      have hj : n+1 ∈ Icc a b := mem_Icc.mpr (by omega)
      rw [sum_Icc_succ_top (by omega),add_assoc,hstep (n+1) hj]
      rw [show (∑ i ∈ Icc a n, z i)+invPhase (t (n+1))*z (n+1) =
        ((∑ i ∈ Icc a n, z i)+invPhase (t n)*z (n+1)) +
          (invPhase (t (n+1))-invPhase (t n))*z (n+1) by ring]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul,hz,mul_one,inv_variation hδ (ht _ hj).1 (ht _ hi).2 (hm n hn hnb)]
      exact (add_le_add_left (ih (by omega)) _).trans_eq (by ring)
  exact aux b hab le_rfl

lemma first_difference (z : ℕ → ℂ) (t : ℕ → ℝ) {a b : ℕ} {δ : ℝ}
    (hδ : 0 < δ) (hab : a ≤ b)
    (hz : ∀ n, ‖z n‖ = 1)
    (he : ∀ n ∈ Icc a b, z (n+1) = z n * wave (-(t n)))
    (ht : ∀ n ∈ Icc a b, δ ≤ t n ∧ t n ≤ 1-δ)
    (hm : ∀ n, a ≤ n → n < b → t (n+1) ≤ t n) :
    ‖∑ n ∈ Icc a b, z n‖ ≤ 1+1/δ := by
  have ha := ht a (mem_Icc.mpr ⟨le_rfl,hab⟩)
  have hb := ht b (mem_Icc.mpr ⟨hab,le_rfl⟩)
  have h := telescope z t hδ hab hz he ht hm
  have heq : ∀ v w : ℂ, ‖v‖ ≤ ‖v+w‖ + ‖w‖ := fun v w ↦ by
    simpa using norm_sub_le (v+w) w
  refine (heq _ (invPhase (t b)*z (b+1))).trans ?_
  rw [norm_mul,hz,mul_one]
  have h₁ := (abs_le.mp (cotan_bound hδ ha.1 ha.2)).1
  have h₂ := (abs_le.mp (cotan_bound hδ hb.1 hb.2)).2
  have h₃ := inv_bound hδ hb.1 hb.2
  rw [show 1/δ = 1/(2*δ)+2*(1/(4*δ)) by ring]
  linarith

end Ptwo.Bil
