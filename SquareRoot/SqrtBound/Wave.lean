import SqrtBound.BlockDefs

open scoped ComplexConjugate
namespace RootSieve
@[simp] lemma wave_zero : wave 0 = 1 := by simp [wave]
lemma wave_add (x y : ℝ) : wave (x+y) = wave x * wave y := by
  simp only [wave, mul_add, Complex.ofReal_add, add_mul, Complex.exp_add]
lemma wave_neg (x : ℝ) : wave (-x) = conj (wave x) := by
  simp [wave, ← Complex.exp_conj, map_ofNat]
lemma wave_sub (x y : ℝ) : wave (x-y) = wave x * conj (wave y) := by
  rw [sub_eq_add_neg, wave_add, wave_neg]
@[simp] lemma norm_wave (x : ℝ) : ‖wave x‖ = 1 := by
  exact Complex.norm_exp_ofReal_mul_I _
end RootSieve
