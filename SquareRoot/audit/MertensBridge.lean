import SqrtBound.SieveInputs
import Mathlib.Tactic.Linarith

/- Independent check of the precise Mertens statement. Published reference:
   J. B. Rosser and L. Schoenfeld (1962), "Approximate formulas for some
   functions of prime numbers", Theorem 8 (3.28), Corollary 1 (3.30).
   Only this check uses the following stronger external formulation. -/
noncomputable section
open Filter RootSieve.Sieve
open scoped Topology
namespace ReviewA

def closedProduct (x : ℝ) : ℝ :=
  ∏ p ∈ Nat.primesLE ⌊x⌋₊, (p:ℝ) / ((p:ℝ)-1)

def rosser : Prop := ∀ x : ℝ, 1 < x →
    gammaExp * Real.log x * (1 - 1 / (2 * (Real.log x)^2)) < closedProduct x ∧
    closedProduct x < gammaExp * Real.log x * (1 + 1 / (Real.log x)^2)

lemma closed_is_strict {x y : ℝ} (hx : 1 < x) (hu : x < y) (hl : (⌈y⌉₊:ℝ) - 1 < x) :
    closedProduct x = Q y := by
  have e : Nat.primesLE ⌊x⌋₊ = smallPrimes y := by
    ext p
    rw [Nat.mem_primesLE, mem_smallPrimes, Nat.le_floor_iff (by linarith : 0 ≤ x)]
    refine and_congr_left' ?_
    constructor
    · exact fun h => lt_of_le_of_lt h hu
    · intro h
      have hc : p+1 ≤ ⌈y⌉₊ := Nat.lt_ceil.mpr h
      have hp : (p:ℝ) + 1 ≤ ⌈y⌉₊ := by exact_mod_cast hc
      linarith
  rw [closedProduct, e, Q]
  apply Finset.prod_congr rfl
  intro p hp
  have hp' : 1 < (p:ℝ) := by exact_mod_cast (mem_smallPrimes.mp hp).2.one_lt
  have h0 : 0 < (p:ℝ) := by linarith
  rw [invFactor, show (1:ℝ) - 1/p = ((p:ℝ)-1)/p by field_simp, inv_div]

lemma closed_error (h : rosser) {x : ℝ} (hx : 1 < x) :
    |closedProduct x - gammaExp * Real.log x| ≤ gammaExp / Real.log x := by
  have hh := Real.log_pos hx
  have hg := gammaExp_pos
  obtain ⟨ha,hb⟩ := h x hx
  have e₁ : gammaExp * Real.log x * (1 - 1 / (2 * (Real.log x)^2)) =
      gammaExp * Real.log x - gammaExp / Real.log x / 2 := by field_simp
  have e₂ : gammaExp * Real.log x * (1 + 1 / (Real.log x)^2) =
      gammaExp * Real.log x + gammaExp / Real.log x := by field_simp
  rw [e₁] at ha
  rw [e₂] at hb
  exact abs_le.mpr ⟨by linarith [div_pos hg hh], by linarith⟩

theorem mertens_of_rosser (h : rosser) : MertensProduct := by
  have hg := gammaExp_pos
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨gammaExp / Real.log 2, div_pos hg hl, ?_⟩
  intro y hy
  have hy1 : 1 < y := by linarith
  have hy0 : 0 < y := by linarith
  have hcy : (⌈y⌉₊:ℝ) - 1 < y := by linarith [Nat.ceil_lt_add_one hy0.le]
  have ht : Tendsto Real.log (𝓝[<] y) (𝓝 (Real.log y)) :=
    (Real.continuousAt_log hy0.ne').continuousWithinAt
  have h₁ : Tendsto (fun x => |Q y - gammaExp * Real.log x|) (𝓝[<] y)
      (𝓝 |Q y - gammaExp * Real.log y|) :=
    (tendsto_const_nhds.sub (tendsto_const_nhds.mul ht)).abs
  have h₂ : Tendsto (fun x => gammaExp / Real.log x) (𝓝[<] y)
      (𝓝 (gammaExp / Real.log y)) :=
    tendsto_const_nhds.div ht (Real.log_pos hy1).ne'
  refine le_trans (le_of_tendsto_of_tendsto h₁ h₂ ?_)
    (div_le_div_of_nonneg_left hg.le hl (Real.log_le_log (by norm_num) hy))
  filter_upwards [Ioo_mem_nhdsLT hy1, Ioo_mem_nhdsLT hcy] with x hx hx'
  rw [← closed_is_strict hx.1 hx.2 hx'.1]
  exact closed_error h hx.1

#print axioms ReviewA.mertens_of_rosser

end ReviewA
