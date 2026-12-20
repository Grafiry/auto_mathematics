import SqrtBound.InitialBlock

/-! Recover Proposition 1 from the uniform estimate on S. -/

open Filter Finset
open scoped BigOperators Topology ContDiff
namespace RootSieve
open Reduce Initial

/-- Any strictly positive slack in the exponent absorbs both dyadic counts.
The choice of slack is uniform in the coefficients and in the ranges. -/
theorem bilinearBound_of_sBound (hS : SBound) : BilinearBound := by
  intro W hs hc η hη hη' δ hδ hδ'
  let θ := (η/8-δ)/4
  have hθ : 0 < θ := by unfold θ; linarith
  have hd : 0 < δ + 2*θ := by positivity
  have hd' : δ + 2*θ < η/8 := by unfold θ; linarith
  obtain ⟨B,hB,hblk⟩ := blocks_estimate hS hs hc hη hη' hd hd'
  refine ⟨B,hB,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ), divBudget_eventually hθ, hblk] with T ht hdiv hT
  intro a b ha hb
  have ht0 := zero_lt_one.trans_le ht
  have hM : 1 ≤ limitM T η := Real.one_le_rpow ht (by linarith)
  have hN : 1 ≤ limitN T η := Real.one_le_rpow ht (by linarith)
  have hm : 1 ≤ ⌊limitM T η⌋₊ := Nat.floor_pos.mpr hM
  have hn : 1 ≤ ⌊limitN T η⌋₊ := Nat.floor_pos.mpr hN
  have ht8 : T ≤ T^8 := le_self_pow₀ ht (by norm_num)
  have hm' := Nat.floor_le (zero_le_one.trans hM)
  have hn' := Nat.floor_le (zero_le_one.trans hN)
  have hx := card_bands hm (hm'.trans ((limitM_le ht hη).trans ht8)) hdiv
  have hy := card_bands hn (hn'.trans ((limitN_le ht hη).trans ht8)) hdiv
  rw [form_blocks]
  calc
    _ ≤ ∑ _M ∈ bands ⌊limitM T η⌋₊, ∑ _N ∈ bands ⌊limitN T η⌋₊,
          B*T^(1-(δ+2*θ)) := by
      apply norm_sum_le_of_le
      intro M hMb
      apply norm_sum_le_of_le
      intro N hNb
      obtain ⟨hM₁,hM₂⟩ := mem_bands hm hMb
      obtain ⟨hN₁,hN₂⟩ := mem_bands hn hNb
      exact hT M N hM₁ hN₁ ((Nat.cast_le.mpr hM₂).trans hm') ((Nat.cast_le.mpr hN₂).trans hn')
        _ _ (restrict_unit _ ha) (restrict_unit _ hb)
    _ ≤ T^θ * (T^θ * (B*T^(1-(δ+2*θ)))) := by
      simp only [sum_const, nsmul_eq_mul]
      gcongr
    _ = B * T^(1-δ) := by
      rw [show 1-δ = θ+(θ+(1-(δ+2*θ))) by ring, Real.rpow_add ht0, Real.rpow_add ht0]
      ring

end RootSieve
