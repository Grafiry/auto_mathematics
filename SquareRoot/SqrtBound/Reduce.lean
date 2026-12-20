import SqrtBound.ReduceOff

/-!
# Section 4: the reduction from S to positive-difference blocks

The square costs two powers of the desired saving. For δ < η/8,
choose ε = (η/4 - 2δ)/4. Apply the block estimate with 2δ + 3ε.
Two factors of T^ε pay for the partitions and one absorbs 5.
-/

noncomputable section
open Filter
namespace RootSieve
namespace Reduce

variable {M N H : ℕ} {T η δ ε ξ : ℝ}

private theorem height_bound (hT : 1 ≤ T) (hξη : ξ ≤ η) (hM : (M:ℝ) ≤ limitM T η)
    (N : ℕ) : height T η M N ≤ N * T^(-ξ) := by
  have ht := zero_lt_one.trans_le hT
  unfold height
  calc
    _ ≤ T^(1-2*η) * N / T^(1-η) := by
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hM (Nat.cast_nonneg _))
        (by positivity)
    _ = N * T^(-η) := by
      rw [mul_comm, mul_div_assoc, ← Real.rpow_sub ht]
      congr 2
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hT (neg_le_neg hξη)) (Nat.cast_nonneg _)

private theorem small_indices (hT : 2 ≤ T) (hη : 0 < η) (hN : (N:ℝ) ≤ limitN T η)
    (hH : (H:ℝ) ≤ N) : ((2*N*H : ℕ):ℝ) ≤ T^8 := by
  have ht : 1 ≤ T := by linarith
  have hn : (N:ℝ) ≤ T :=
    hN.trans ((Real.rpow_le_rpow_of_exponent_le ht
      (by linarith : 1/3 - 6*η ≤ 1)).trans_eq (Real.rpow_one _))
  have hh := hH.trans hn
  push_cast
  calc
    _ ≤ T*T*T := by gcongr
    _ = T^3 := by ring
    _ ≤ _ := pow_le_pow_right₀ ht (by decide : 3 ≤ (8:ℕ))

private theorem absorb {M N H P Y : ℝ} (hM : 0 ≤ M) (hN : 0 ≤ N)
    (hP : 0 ≤ P) (hY : 5 ≤ Y) (hH : H ≤ N*P) (heq : Y^3 * P = (T^(-δ))^2) :
    M * (N*H*Y * (3*M) + 2*(Y^2 * (M*N^2*P))) ≤ (M*N*T^(-δ))^2 := by
  have hy : 0 ≤ Y := by linarith
  calc
    _ ≤ M * (N*(N*P)*Y^2 * (3*M) + 2*(Y^2 * (M*N^2*P))) := by
      have hy' : Y ≤ Y^2 := by nlinarith
      apply mul_le_mul_of_nonneg_left _ hM
      apply add_le_add_left
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact mul_le_mul (mul_le_mul_of_nonneg_left hH hN) hy' hy (by positivity)
    _ = (M*N)^2 * (Y^2 * (5*P)) := by ring
    _ ≤ (M*N)^2 * (Y^2 * (Y*P)) := by gcongr
    _ = _ := by rw [← mul_assoc (Y^2), ← pow_succ, heq, mul_pow (M*N)]

private theorem scale_identity (hT : 1 ≤ T) (ε δ : ℝ) :
    (T^ε)^3 * T^(-(2*δ + 3*ε)) = (T^(-δ))^2 := by
  have ht := zero_lt_one.trans_le hT
  rw [← Real.rpow_mul_natCast ht.le, ← Real.rpow_add ht, ← Real.rpow_mul_natCast ht.le]
  push_cast
  congr 1
  ring

private theorem K_bound {D K : ℕ} (hD : 1 ≤ D)
    (hh : 1 ≤ height T η M N) (hK : K ≤ ⌊height T η M N⌋₊*N/D) :
    (K:ℝ) ≤ height T η M N * ((N:ℝ)/D) := by
  have hd : 0 < (D:ℝ) := by exact_mod_cast hD
  rw [← mul_div_assoc, le_div_iff₀ hd]
  have h := (Nat.le_div_iff_mul_le hD).mp hK
  have h' : (K:ℝ)*D ≤ (⌊height T η M N⌋₊:ℝ)*N := by exact_mod_cast h
  exact h'.trans (mul_le_mul_of_nonneg_right
    (Nat.floor_le (zero_le_one.trans hh)) (Nat.cast_nonneg _))

end Reduce

theorem sBound_of_offBound (hOff : OffBound) : SBound := by
  obtain ⟨ψ, hψ, hψ₁⟩ := Reduce.make_window
  intro η hη hη' δ hδ hδ'
  let ε := (η/4 - 2*δ)/4
  have hε : 0 < ε := by unfold ε; linarith
  let ξ := 2*δ + 3*ε
  have hξ : 0 < ξ := by unfold ξ; positivity
  have hξ' : ξ < η/4 := by unfold ξ ε; linarith
  filter_upwards [hOff ψ hψ η hη hη' ξ hξ hξ', divBudget_eventually hε,
    eventually_ge_atTop 2, (tendsto_rpow_atTop hε).eventually (eventually_ge_atTop 5)] with
    T hTOff hB hT hY
  have ht : 1 ≤ T := by linarith
  have ht₀ := zero_lt_one.trans_le ht
  intro M N hM hN hMT hNT hh x hx hx' a b ha hb
  let H := ⌊height T η M N⌋₊
  have hH : 1 ≤ H := Nat.floor_pos.mpr hh
  have hh' : (H:ℝ) ≤ height T η M N := Nat.floor_le (zero_le_one.trans hh)
  have hHN : (H:ℝ) ≤ N := by
    simpa using hh'.trans (Reduce.height_bound ht hη.le hMT N)
  have hHξ : (H:ℝ) ≤ N * T^(-ξ) :=
    hh'.trans (Reduce.height_bound ht (by linarith) hMT N)
  have hf : Reduce.FiniteOff ψ M N H x ((M:ℝ)*N^2*T^(-ξ)) := by
    intro D K hD hDN hK hK'
    exact hTOff M N hM hN hMT hNT hh x hx hx' D K hD hDN hK (Reduce.K_bound hD hh hK')
  apply le_of_sq_le_sq _ (by positivity)
  refine (Reduce.finite_bound hψ hψ₁ hM hN hH (by positivity) (by positivity) hB
    (Reduce.small_indices hT hη hNT hHN) hf ha hb).trans ?_
  exact Reduce.absorb (by positivity) (by positivity) (by positivity) hY hHξ
    (Reduce.scale_identity ht ε δ)

end RootSieve
