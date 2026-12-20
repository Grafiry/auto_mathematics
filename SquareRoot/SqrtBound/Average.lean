import SqrtBound.Sampling

/-! All shift sizes are averaged with their own frequency. -/
noncomputable section
open Finset Classical
namespace RootSieve

lemma sqrt_recip_sum (Q : ℕ) :
    ∑ q ∈ Icc 1 Q, 1 / Real.sqrt (q:ℝ) ≤ 2 * Real.sqrt Q := by
  induction Q with
  | zero => simp
  | succ q ih =>
    rw [sum_Icc_succ_top (by omega)]
    have h₁ : 0 < Real.sqrt (↑(q+1):ℝ) := by positivity
    have h₂ : Real.sqrt q ≤ Real.sqrt (↑(q+1):ℝ) :=
      Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ q)
    have he : (Real.sqrt (↑(q+1):ℝ) + Real.sqrt q) *
        (Real.sqrt (↑(q+1):ℝ) - Real.sqrt q) = 1 := by
      rw [← sq_sub_sq,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
      push_cast
      ring
    have h₃ : 1 / Real.sqrt (↑(q+1):ℝ) ≤
         2*(Real.sqrt (↑(q+1):ℝ) - Real.sqrt q) := by
      apply (div_le_iff₀ h₁).mpr
      nlinarith only [he, sq_nonneg (Real.sqrt (↑(q+1):ℝ) - Real.sqrt q)]
    linarith only [ih,h₃]

namespace Frame
variable (s : Frame) {A : Finset Triple} {I : Finset ℕ} {a : ℕ → ℂ} {D Y : ℝ}

def corrs (I : Finset ℕ) (a : ℕ → ℂ) (i : Label) : ℝ :=
  ∑ q ∈ Icc 1 s.Q with eligible s.H i.1.2.1 i.1.2.2 q,
    ‖corr I (twistRoot s.x (den i.1) i.2 a) q‖

lemma corrs_nonneg (I : Finset ℕ) (a : ℕ → ℂ) (i : Label) :
    0 ≤ s.corrs I a i := by unfold corrs; positivity

lemma corrs_sum (A : Finset Triple) (I : Finset ℕ) (a : ℕ → ℂ) :
    ∑ i ∈ A ×ˢ dual s.L, s.corrs I a i =
      ∑ q ∈ Icc 1 s.Q, s.corrMass A I a q := by
  unfold corrs corrMass eligibleSet
  simp_rw [sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro q _
  rw [← filter_product_left, sum_filter]

lemma radical_nonneg : 0 ≤ s.radical := Real.sqrt_nonneg _

lemma corrs_bound (hD : 1 ≤ D) (hs : DoubleNormBound D)
    (hA : s.Good A) (hi : I ⊆ Icc s.K (4*s.K)) (ha : UnitCoeffs a)
    (hT : 4 ≤ s.T) (hDY : D ≤ Y) (hY : 2^36 ≤ Y) (hd : DivBudget s.T Y)
    (hv : 0 ≤ s.p.v) :
    ∑ i ∈ A ×ˢ dual s.L, s.corrs I a i ≤ 4*Y^4*s.radical*s.Q := by
  rw [s.corrs_sum]
  have h := s.radical_nonneg
  have hq₀ := s.qPos
  apply (sum_le_sum (fun q hq => s.corr_bound hD hs hA hi ha hT hDY hY hd hv hq)).trans
  calc
    _ = (Y^4*s.radical*Real.sqrt s.Q₀) * ∑ q ∈ Icc 1 s.Q, 1 / Real.sqrt q := by
      rw [mul_sum]
      apply sum_congr rfl
      intros
      ring
    _ ≤ (Y^4*s.radical*Real.sqrt s.Q₀) * (2*Real.sqrt s.Q₀) :=
      mul_le_mul_of_nonneg_left ((sqrt_recip_sum _).trans
        (by gcongr; exact s.Qle)) (by positivity)
    _ = 2*Y^4*s.radical*s.Q₀ := by
      rw [show Y^4*s.radical*Real.sqrt s.Q₀*(2*Real.sqrt s.Q₀) =
        2*Y^4*s.radical*(Real.sqrt s.Q₀)^2 by ring,Real.sq_sqrt s.qPos.le]
    _ ≤ 2*Y^4*s.radical*(2*s.Q) := by gcongr; exact s.Qclose hv
    _ = _ := by ring
end Frame
end RootSieve
