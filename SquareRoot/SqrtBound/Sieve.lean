import SqrtBound.SieveLimit

/-! Section 2, including the final change of variables through every real z. -/

open Filter
namespace RootSieve

/-- Specialization of Section 2 to the exact estimate in Proposition 1. -/
theorem sieveTransferEventual (hI : Sieve.IwaniecUpper) (hM : Sieve.MertensProduct)
    (hB : BilinearBound) : SquareRootEventual := by
  intro ε hε
  have hs := Real.tendsto_sqrt_atTop.eventually (Sieve.eventual_at_squares hI hM hB hε)
  filter_upwards [eventually_ge_atTop (0:ℝ), hs] with z hz hb
  rwa [Real.sq_sqrt hz] at hb

/-- Nonnegativity supplies the coboundedness required for a real limsup. -/
theorem primeRatio_eventually_nonneg : ∀ᶠ z in atTop, 0 ≤ primeRatio z := by
  filter_upwards [eventually_ge_atTop (1:ℝ)] with z hz
  have hπ : Nat.primeCounting ⌊z⌋₊ ≤ Nat.primeCounting ⌊z + Real.sqrt z⌋₊ :=
    Nat.monotone_primeCounting (Nat.floor_mono (le_add_of_nonneg_right (Real.sqrt_nonneg z)))
  exact div_nonneg (mul_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hπ)) (Real.log_nonneg hz))
    (Real.sqrt_nonneg z)

theorem squareRootUpper_of_eventual (h : SquareRootEventual) : SquareRootUpper := by
  apply le_of_forall_pos_le_add
  intro ε hε
  exact limsup_le_of_le
    (isCoboundedUnder_le_of_eventually_le atTop primeRatio_eventually_nonneg) (h ε hε)

theorem sieveTransferUpper (hI : Sieve.IwaniecUpper) (hM : Sieve.MertensProduct)
    (hB : BilinearBound) : SquareRootUpper :=
  squareRootUpper_of_eventual (sieveTransferEventual hI hM hB)

end RootSieve
