import SqrtBound.ReduceTriple

/-!
# Summing the positive-difference blocks

Only two dyadic partitions are used. Each partition costs at most Y
from the same uniform divisor estimate as in the diagonal.
-/

noncomputable section
open Finset
namespace RootSieve.Reduce

variable {M N H D R K : ℕ} {ψ : ℝ → ℝ} {x T Y V : ℝ}

def piece (R K : ℕ) := (diffRange R).filter (fun k => base R k = K)

theorem piece_sub (hR : 1 ≤ R) (K : ℕ) : piece R K ⊆ Icc K (4*K) := by
  intro k hk
  obtain ⟨hk', hbase⟩ := mem_filter.mp hk
  obtain ⟨hl, hu⟩ := mem_Icc.mp hk'
  have h := base_range hR hl hu
  rw [hbase] at h
  exact mem_Icc.mpr ⟨h.1, h.2.le⟩

theorem group_le (hD : 1 ≤ D) (hN : 1 ≤ N) (ψ : ℝ → ℝ) (M H : ℕ) (x : ℝ) :
    ∑ u ∈ group N D, ‖positivePart ψ M H x (joinTriple u)‖ ≤
      ∑ K ∈ bands (H*N/D), off ψ M H x (group N D) (piece (H*N/D) K) := by
  unfold off
  rw [sum_comm]
  refine sum_le_sum fun u hu => ?_
  rw [positive_differences hD hN (valid_group hN hu)]
  rw [← sum_bands (H*N/D) (diffRange (H*N/D)) (fun k => k)]
  exact norm_sum_le _ _

def FiniteOff (ψ : ℝ → ℝ) (M N H : ℕ) (x V : ℝ) : Prop :=
  ∀ D K : ℕ, 1 ≤ D → D ≤ N → 1 ≤ K → K ≤ H*N/D →
    ∀ A : Finset Triple, (∀ u ∈ A, valid N D u) →
    ∀ I : Finset ℕ, I ⊆ Icc K (4*K) → off ψ M H x A I ≤ V

theorem positive_le (hN : 1 ≤ N) (hH : 1 ≤ H) (hv : 0 ≤ V) (hy : 0 ≤ Y)
    (hb : DivBudget T Y) (hsmall : ((2*N*H : ℕ):ℝ) ≤ T^8)
    (hoff : FiniteOff ψ M N H x V) :
    positiveTotal ψ M N H x ≤ Y^2 * V := by
  have hNH : H*N ≤ 2*N*H := by rw [Nat.mul_comm H]; nlinarith
  have hN' : (N:ℝ) ≤ T^8 := by
    have h : N ≤ H*N := Nat.le_mul_of_pos_left N hH
    exact (Nat.cast_le.mpr (h.trans hNH)).trans hsmall
  rw [positive_reindex]
  calc
    _ ≤ ∑ _ ∈ bands N, Y * V := by
      refine sum_le_sum fun D hD => ?_
      obtain ⟨hD₁, hD₂⟩ := mem_bands hN hD
      have hR : 1 ≤ H*N/D := (Nat.le_div_iff_mul_le hD₁).mpr
        (by simpa using hD₂.trans (Nat.le_mul_of_pos_left N hH))
      have hR' : ((H*N/D : ℕ):ℝ) ≤ T^8 :=
        (Nat.cast_le.mpr ((Nat.div_le_self _ _).trans hNH)).trans hsmall
      refine (group_le hD₁ hN ψ M H x).trans ?_
      calc
        _ ≤ ∑ _ ∈ bands (H*N/D), V := by
          refine sum_le_sum fun K hK => ?_
          obtain ⟨hK₁, hK₂⟩ := mem_bands hR hK
          exact hoff D K hD₁ hD₂ hK₁ hK₂ _ (fun _ hu => valid_group hN hu) _ (piece_sub hR K)
        _ ≤ _ := by
          rw [sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (card_bands hR hR' hb) hv
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul, sq, mul_assoc]
      exact mul_le_mul_of_nonneg_right (card_bands hN hN' hb) (mul_nonneg hy hv)

theorem finite_bound {a b : ℕ → ℂ} (hψ : Window ψ) (hψ₁ : ∀ v, ψ v ≤ 1)
    (hM : 1 ≤ M) (hN : 1 ≤ N) (hH : 1 ≤ H) (hv : 0 ≤ V) (hy : 0 ≤ Y)
    (hb : DivBudget T Y) (hsmall : ((2*N*H : ℕ):ℝ) ≤ T^8)
    (hoff : FiniteOff ψ M N H x V) (ha : UnitCoeffs a) (hb' : UnitCoeffs b) :
    ‖S M N H x a b‖^2 ≤ M * ((N:ℝ)*H*Y * (3*M) + 2*(Y^2 * V)) := by
  refine (cauchy hψ hM N H x ha b).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  refine (energy_split hψ hψ₁ _ _ _ _ hb').trans ?_
  exact add_le_add (mul_le_mul_of_nonneg_right (zero_count hb hN hsmall) (by positivity))
    (mul_le_mul_of_nonneg_left (positive_le hN hH hv hy hb hsmall hoff) (by norm_num))

end RootSieve.Reduce
