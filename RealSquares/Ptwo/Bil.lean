import Ptwo.BilLimit

/-! The common-square estimate with a half-power saving in the error,
and the original statement as a direct corollary. -/
noncomputable section
open Finset
namespace Ptwo
open Bil

theorem bilinearHalfBound : BilinearHalfBound := by
  intro x P R K A S y hx hp hu hr hk hK hA hS
  have hr0 := zero_lt_one.trans_le hr
  have hμ : 0 ≤ bilErrorSq (H x) P R K :=
    mul_nonneg (div_nonneg (by norm_num) (by linarith : 0 ≤ Real.log P))
      (scale_nonneg (R:=R) hx hp hk)
  refine (average_abs hx hp hS y hA).trans ?_
  have hhalf := halfNorm_nonneg R S y
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow (halfNorm R S y),Real.sq_sqrt hμ]
  exact mean_cauchy hx hp hu hr0 hk hK hA hS y

theorem bilinearBound : BilinearBound := by
  intro x P R K A S y hx hp hu hr hk hK hA hS
  exact (bilinearHalfBound x P R K A S y hx hp hu hr hk hK hA hS).trans
    (mul_le_mul_of_nonneg_right (halfNorm_le (zero_lt_one.trans_le hr) hS y)
      (Real.sqrt_nonneg _))

end Ptwo
