import SqrtBound.OffMass
import SqrtBound.OffScale

/-!
# Summing the reciprocal transform errors

The transform is applied on the interval established by Frame.num_range.
The k-independent error is charged only after summing the nonnegative
weights. Its two terms then use different upper bounds for that sum.
-/

noncomputable section
open Finset
namespace RootSieve.Off

variable (s : Frame) {A : Finset Triple} {I : Finset ℕ} {ψ : ℝ → ℝ} {R : ℝ}

private theorem weighted_triangle (I : Finset ℕ) (w : ℕ → ℕ) (f g : ℕ → ℂ)
    {Y : ℝ} (h : ∀ k ∈ I, ‖f k - g k‖ ≤ Y) :
    ‖∑ k ∈ I, (w k : ℂ) * f k‖ ≤
      ‖∑ k ∈ I, (w k : ℂ) * g k‖ + (∑ k ∈ I, (w k : ℝ)) * Y := by
  have e : ∑ k ∈ I, (w k : ℂ) * f k = (∑ k ∈ I, (w k : ℂ) * g k) +
      ∑ k ∈ I, (w k : ℂ) * (f k-g k) := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun k _ => by rw [← mul_add, add_sub_cancel]
  rw [e, sum_mul]
  refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
  refine norm_sum_le_of_le _ fun k hk => ?_
  rw [norm_mul, Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left (h k hk) (Nat.cast_nonneg _)

theorem transform
    (hA : s.Good A) (hi : I ⊆ Icc s.K (4*s.K))
    (hR : ∀ (c k : ℕ), 1 ≤ c → 1 ≤ k →
      (s.M:ℝ)*s.F/8 ≤ s.x*k/c → s.x*k/c ≤ 32*s.M*s.F →
      ‖B ψ s.M s.x c k - ∑ l ∈ dual (s.F/s.M), leading ψ s.M s.x c k l‖ ≤
        R * bError s.M s.F) :
    off ψ s.M s.H s.x A I ≤ leadMean ψ s.M s.H s.x s.L A I +
      mass s A I * (R*bError s.M s.F) := by
  unfold off leadMean mass
  rw [sum_mul, ← sum_add_distrib, s.L_eq]
  refine sum_le_sum fun u hu => ?_
  refine weighted_triangle _ _ _ _ fun k hk => ?_
  have hc := (s.pos_triple (hA u hu)).2.2.2
  have hk' := s.K1.trans (mem_Icc.mp (hi hk)).1
  have hx := s.num_range (hA u hu) (hi hk)
  exact hR _ _ hc hk' hx.1 hx.2

theorem error_le (hT : 2 ≤ s.T) (hR : 0 ≤ R)
    (hA : s.Good A) (hi : I ⊆ Icc s.K (4*s.K)) :
    mass s A I * (R*bError s.M s.F) ≤
      16 * R * (logCost s.p.η + 20) * scale s := by
  have h₁ : mass s A I * loss s ≤ 16 * (logCost s.p.η * scale s) := by
    calc
      _ ≤ 16*s.C * s.H₀^2 * loss s :=
        mul_le_mul_of_nonneg_right (mass_pair s hA I) (loss_nonneg s)
      _ = 16 * (s.C*s.H₀^2 * loss s) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (coarse_loss_le s hT) (by norm_num)
  have h₂ : mass s A I * ((s.M:ℝ)/s.F) ≤ 16 * 20 * scale s := by
    calc
      _ ≤ 16*s.C * (20*s.K*s.W) * ((s.M:ℝ)/s.F) :=
        mul_le_mul_of_nonneg_right (mass_interval s hA hi)
          (div_nonneg s.Mpos.le s.Fpos.le)
      _ = (16*20) * (s.C*s.K*s.W * ((s.M:ℝ)/s.F)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (short_le s) (by norm_num)
  calc
    _ ≤ mass s A I * (R * (loss s + (s.M:ℝ)/s.F)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (bError_le s) hR)
        (mass_nonneg s A I)
    _ = R * (mass s A I * loss s + mass s A I * ((s.M:ℝ)/s.F)) := by ring
    _ ≤ R * (16 * (logCost s.p.η * scale s) + 16 * 20 * scale s) :=
      mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) hR
    _ = _ := by ring

end RootSieve.Off
