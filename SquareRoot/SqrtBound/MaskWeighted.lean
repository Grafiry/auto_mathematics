import SqrtBound.MaskDifference

/-!
# Removing the multiplicity after fixing a common support

A finite Fourier expansion on the required range suffices. This module
establishes exactly how the total variation enters the final bound.
-/

noncomputable section
open Finset
namespace RootSieve.Mask

variable {H K Q r s : ℕ} {I : Finset ℕ} {f : ℕ → ℂ}

def logScale (H K r s : ℕ) : ℝ := 1 + Real.log (2 + H + K + r + (s : ℝ))

def budget (H K r s : ℕ) : ℝ := 15 * logScale H K r s ^ 2 * (1 + (H : ℝ)/r)

structure Expansion (H K r s : ℕ) where
  freq : Finset ℕ
  coeff : ℕ → ℂ
  wave : ℕ → ℂ
  unit : ∀ a ∈ freq, ‖wave a‖ = 1
  mass : ∑ a ∈ freq, ‖coeff a‖ ≤ budget H K r s
  repr : ∀ k ≤ 4*K, (mult H r s k : ℂ) = ∑ a ∈ freq, coeff a * wave a ^ k

def weighted (H r s : ℕ) (f : ℕ → ℂ) (k : ℕ) : ℂ := (mult H r s k : ℂ) * f k

theorem sum_on_cut (D : ShiftData H K Q r s) (hQ : Q ≤ K)
    (hI : I ⊆ Icc K (4*K)) (f : ℕ → ℂ) :
    (D.shifts.card : ℂ) * (∑ k ∈ I, weighted H r s f k) =
      ∑ k ∈ D.cut, row I D.shifts (weighted H r s f) k := by
  unfold row
  rw [sum_comm]
  calc
    _ = ∑ _ ∈ D.shifts, ∑ k ∈ I, weighted H r s f k := by rw [sum_const, nsmul_eq_mul]
    _ = _ := by
      refine sum_congr rfl fun j hj => ?_
      rw [← sum_translate hI ((D.small j hj).trans hQ)]
      symm
      apply sum_subset D.inside
      intro k _ hk
      by_cases hx : k+j ∈ I
      · have hm : mult H r s (k+j) = 0 := by
          by_contra hm
          exact hk (D.hit j hj k (mem_Icc.mp (hI hx)).2 hm)
        simp [restrictTo, hx, weighted, hm]
      · simp [restrictTo, hx]

theorem expand_on_cut (E : Expansion H K r s) (D : ShiftData H K Q r s) (hQ : Q ≤ K)
    (hI : I ⊆ Icc K (4*K)) (f : ℕ → ℂ) :
    (D.shifts.card : ℂ) * (∑ k ∈ I, weighted H r s f k) =
      ∑ a ∈ E.freq, E.coeff a * (∑ k ∈ D.cut, row I D.shifts (twist (E.wave a) f) k) := by
  rw [sum_on_cut D hQ hI]
  simp only [row, mul_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  by_cases h : k+j ∈ I
  · simp only [restrictTo, ite_eq_left h, weighted, E.repr _ (mem_Icc.mp (hI h)).2,
      sum_mul, twist, mul_assoc]
  · simp [restrictTo, h]

theorem weighted_sq (E : Expansion H K r s) (D : ShiftData H K Q r s)
    (hQ : Q ≤ K) (hI : I ⊆ Icc K (4*K)) (hf : UnitCoeffs f) :
    ((D.shifts.card : ℝ) * ‖∑ k ∈ I, weighted H r s f k‖)^2 ≤
      budget H K r s ^ 2 *
        (D.cut.card * (D.shifts.card * (4*(K:ℝ)+1 + 2*corrSum H Q r s I f))) := by
  let V := (D.cut.card : ℝ) * (D.shifts.card * (4*(K:ℝ)+1 + 2*corrSum H Q r s I f))
  have hv : 0 ≤ V := by
    have hc : 0 ≤ corrSum H Q r s I f := corrSum_nonneg
    unfold V
    positivity
  have h : (D.shifts.card : ℝ) * ‖∑ k ∈ I, weighted H r s f k‖ ≤
      budget H K r s * Real.sqrt V := by
    rw [← Complex.norm_natCast, ← norm_mul, expand_on_cut E D hQ hI]
    calc
      _ ≤ ∑ a ∈ E.freq, ‖E.coeff a‖ * Real.sqrt V := by
        refine norm_sum_le_of_le _ fun a ha => ?_
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left
          (Real.le_sqrt_of_sq_le (twisted_block D hQ hI hf (E.unit a ha))) (norm_nonneg _)
      _ ≤ _ := by
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right E.mass (Real.sqrt_nonneg _)
  refine (pow_le_pow_left₀ (by positivity) h 2).trans_eq ?_
  rw [mul_pow, Real.sq_sqrt hv]

private theorem absorb {J M Q K G B x : ℝ}
    (hJ : 0 < J) (hQ : 0 < Q) (hK : 1 ≤ K) (hG : 0 ≤ G)
    (hratio : M*Q ≤ 15*K*J)
    (h : (J*x)^2 ≤ B^2*(M * (J*(4*K+1+2*G)))) :
    x^2 ≤ 75*B^2 * (K^2/Q + K/Q*G) := by
  apply le_of_mul_le_mul_left _ (pow_pos hJ 2)
  rw [mul_pow] at h
  have hM' : M ≤ 15*K*J/Q := (le_div_iff₀ hQ).2 hratio
  have hK' : 4*K+1+2*G ≤ 5*(K+G) := by linarith
  have hK₀ : 0 ≤ K := by linarith
  calc
    _ ≤ _ := h
    _ ≤ B^2 * ((15*K*J/Q) * (J * (5*(K+G)))) := by
      gcongr
    _ = _ := by field_simp; ring

theorem of_expansion (E : Expansion H K r s)
    (hH : 1 ≤ H) (hQ : 1 ≤ Q) (hQK : Q ≤ K) (hr : 1 ≤ r) (hrK : r ≤ K)
    (hs : Nat.Coprime r s) (hI : I ⊆ Icc K (4*K)) (hf : UnitCoeffs f) :
    ‖∑ k ∈ I, (mult H r s k : ℂ) * f k‖ ^ 2 ≤
      16875 * (1 + Real.log (2 + H + K + r + (s : ℝ))) ^ 4 * (1 + (H : ℝ) / r) ^ 2 *
      ((K : ℝ) ^ 2 / Q + (K : ℝ) / Q * corrSum H Q r s I f) := by
  obtain ⟨D⟩ := shiftData_exists hH hr hrK hs Q
  have hJ : 0 < (D.shifts.card : ℝ) := by exact_mod_cast D.pos
  have hratio : (D.cut.card : ℝ)*Q ≤ 15*(K:ℝ)*D.shifts.card := by exact_mod_cast D.ratio
  have hK : 1 ≤ (K:ℝ) := by exact_mod_cast hQ.trans hQK
  have hQ' : 0 < (Q:ℝ) := by exact_mod_cast (show 0 < Q from hQ)
  refine (absorb hJ hQ' hK corrSum_nonneg hratio
    (weighted_sq E D hQK hI hf)).trans_eq ?_
  unfold budget logScale
  ring

end RootSieve.Mask
