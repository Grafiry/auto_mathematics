import Ptwo.Dickman
import Mathlib.Tactic.IntervalCases

/-! Half steps in the renewal identity avoid fine numerical quadrature
in the two-capacity test. -/
noncomputable section
open Filter MeasureTheory Set
namespace Ptwo

lemma T_three : T 3 = 2 * eg⁻¹ := by
  have hb : below (3:ℝ) = {2} := by
    ext p
    rw [mem_below, Finset.mem_singleton]
    constructor
    · intro h
      have hu : p < 3 := by exact_mod_cast h.1
      have hl := h.2.two_le
      omega
    · rintro rfl
      exact ⟨by norm_num, Nat.prime_two⟩
  rw [T,hb, Finset.prod_singleton, factor]
  norm_num
  ring

lemma T_three_bounds : 1.1229 ≤ T 3 ∧ T 3 ≤ 1.123 := by
  rw [T_three]
  constructor <;> linarith only [eg_inv_bounds.1, eg_inv_bounds.2]

namespace Dickman
variable {ρ : ℝ → ℝ} (h : Dickman ρ)
include h

theorem anti_one : AntitoneOn ρ (Ici 1) := by
  apply antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun t => -ρ (t-1)/t)
    (convex_Ici (1:ℝ))
  · exact h.cont.mono fun t ht => mem_Ioi.mpr (lt_of_lt_of_le zero_lt_one (mem_Ici.mp ht))
  · rw [interior_Ici]
    exact fun t ht => (h.der t ht).hasDerivWithinAt
  · rw [interior_Ici]
    intro t ht
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (h.pos _))
      (zero_le_one.trans (le_of_lt ht))

theorem anti : AntitoneOn ρ (Ici 0) := by
  intro a ha b _ hab
  rcases le_total 1 a with h₁|h₁
  · exact h.anti_one h₁ (h₁.trans hab) hab
  · rw [h.one a ⟨ha,h₁⟩]
    rcases le_total b 1 with h₂|h₂
    · exact (h.one b ⟨le_trans ha hab,h₂⟩).le
    · exact (h.anti_one (mem_Ici.mpr le_rfl) h₂ h₂).trans (h.one _ ⟨zero_le_one,le_rfl⟩).le

theorem int_lower {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    (b-a)*ρ b ≤ ∫ t in a..b, ρ t := by
  have hc := intervalIntegral.integral_mono_on (μ := volume) hab
    (f := fun _ => ρ b) intervalIntegrable_const (h.integrable.intervalIntegrable)
    (fun _ ht => h.anti (ha.trans ht.1) (ha.trans hab) ht.2)
  rwa [intervalIntegral.integral_const,smul_eq_mul] at hc

lemma half_step {x : ℝ} (hx : 1 < x) : ρ (x-1/2) ≤ (2*x-1) * ρ x := by
  have ha := h.int_lower (show 0 ≤ x-1 by linarith) (show x-1 ≤ x-1/2 by linarith)
  have hb := h.int_lower (show 0 ≤ x-1/2 by linarith) (show x-1/2 ≤ x by linarith)
  have he := add_le_add ha hb
  rw [intervalIntegral.integral_add_adjacent_intervals h.integrable.intervalIntegrable
    h.integrable.intervalIntegrable, ← h.renewal _ hx] at he
  linarith only [he]

lemma half_lower (n : ℕ) : 1 / (n.factorial:ℝ) ≤ ρ (((n:ℝ)+1)/2) := by
  induction n with
  | zero => rw [h.one _ (by norm_num)]; norm_num
  | succ n ih =>
    rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
    by_cases h₀ : n = 0
    · subst n; rw [h.one _ (by norm_num)]; norm_num
    have hx : 1 < ((n:ℝ)+1+1)/2 := by
      have : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero h₀
      linarith
    have hu := h.half_step hx
    rw [show ((n:ℝ)+1+1)/2-1/2 = ((n:ℝ)+1)/2 by ring,
      show 2*(((n:ℝ)+1+1)/2)-1 = n+1 by ring] at hu
    rw [mul_comm, ← div_div]
    exact (div_le_iff₀' (by positivity : (0:ℝ)<n+1)).mpr (ih.trans hu)

lemma half_tail {v : ℝ} {k : ℕ} (hk : v ≤ (k:ℝ)/2 * T 3) :
    F (cumulative ρ) (T 3) v ≤ 2 - 1.1229/(2*(k.factorial:ℝ)) := by
  have hn : (0:ℝ) ≤ k := by positivity
  have hL := h.int_lower (show 0 ≤ (k:ℝ)/2 by positivity)
    (show (k:ℝ)/2 ≤ (k+1)/2 by linarith)
  rw [← h.jsub (by positivity) (by positivity)] at hL
  have hm := h.jmono ((div_le_iff₀ (T_pos 3)).mpr hk)
  have hr := h.half_lower k
  have ht : cumulative ρ (v / T 3) ≤ eg - 1/(2*(k.factorial:ℝ)) := by
    rw [show (1:ℝ)/(2*k.factorial) = 1/2*(1/(k.factorial:ℝ)) by ring]
    linarith only [h.jcap (((k:ℝ)+1)/2), hm,hr,hL]
  calc
    _ ≤ T 3 * (eg - 1/(2*(k.factorial:ℝ))) := mul_le_mul_of_nonneg_left ht (T_pos _).le
    _ = 2 - T 3/(2*(k.factorial:ℝ)) := by
      rw [mul_sub, show T 3*eg=2 by rw [T_three,mul_assoc,inv_mul_cancel₀ eg_pos.ne',mul_one]]
      ring
    _ ≤ _ := by gcongr; exact T_three_bounds.1
end Dickman
end Ptwo
