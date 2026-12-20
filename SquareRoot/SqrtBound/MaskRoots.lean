import SqrtBound.MaskDefs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Equally spaced points on the unit circle

Finite Fourier inversion and a chord bound with constants, including
the one-point grid.
-/

noncomputable section
open Finset
open scoped ComplexConjugate Real
namespace RootSieve.Mask

def node (N : ℕ) : ℂ := Complex.exp (Complex.I * ((2*π/N : ℝ) : ℂ))

theorem node_norm (N : ℕ) : ‖node N‖ = 1 := by
  rw [node, mul_comm, Complex.norm_exp_ofReal_mul_I]

theorem node_pow (N j : ℕ) :
    node N ^ j = Complex.exp (Complex.I * ((2*π*j/N : ℝ) : ℂ)) := by
  rw [node, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem node_order {N : ℕ} (hN : 0 < N) : node N ^ N = 1 := by
  rw [node_pow, mul_div_cancel_right₀ _ (by positivity : (N:ℝ) ≠ 0)]
  push_cast
  rw [mul_comm, Complex.exp_two_pi_mul_I]

theorem node_scale {r N : ℕ} (hr : 0 < r) (hN : 0 < N) :
    node (r*N) ^ N = node r := by
  rw [node_pow, node]
  congr 3
  push_cast
  field_simp

theorem node_mod {N : ℕ} (hN : 0 < N) (j : ℕ) : node N ^ (j%N) = node N ^ j := by
  calc
    _ = node N ^ (j%N + N*(j/N)) := by rw [pow_add, pow_mul, node_order hN, one_pow, mul_one]
    _ = _ := by rw [Nat.mod_add_div]

theorem sum_node_perm {N : ℕ} (hN : 0 < N) (g : ℕ → ℕ)
    (hg : ∀ x y, g x ≡ g y [MOD N] → x ≡ y [MOD N]) (F : ℂ → ℝ) :
    ∑ j ∈ range N, F (node N ^ g j) = ∑ j ∈ range N, F (node N ^ j) := by
  let p (j : ℕ) := g j % N
  have inj : Set.InjOn p ↑(range N) := by
    intro j hj k hk h
    exact (hg j k h).eq_of_lt_of_lt (mem_range.mp hj) (mem_range.mp hk)
  have perm : (range N).image p = range N := by
    refine eq_of_subset_of_card_le ?_ ((card_image_iff.mpr inj).symm.le)
    intro j hj
    obtain ⟨k, _, rfl⟩ := mem_image.mp hj
    exact mem_range.mpr (Nat.mod_lt _ hN)
  conv_rhs => rw [← perm, sum_image inj]
  simp only [p, node_mod hN]

private theorem sin_bound {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) :
    2 * min x (1-x) ≤ Real.sin (π*x) := by
  by_cases h : x ≤ 1-x
  · rw [min_eq_left h]
    convert Real.le_sin_mul (x := 2*x) (by positivity) (by linarith) using 1
    ring_nf
  · rw [min_eq_right (le_of_not_ge h)]
    rw [← Real.sin_pi_sub (π*x)]
    convert Real.le_sin_mul (x := 2*(1-x)) (by linarith) (by linarith) using 1
    ring_nf

theorem node_chord {N j : ℕ} (hN : 0 < N) (hj : j ≤ N) :
    4 * (min j (N-j) : ℕ) / (N:ℝ) ≤ ‖node N ^ j - 1‖ := by
  have hNr : 0 < (N:ℝ) := by exact_mod_cast hN
  have hjr : (j:ℝ) ≤ N := by exact_mod_cast hj
  rw [node_pow, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs]
  have hs := sin_bound (x := (j:ℝ)/N) (by positivity) ((div_le_one hNr).mpr hjr)
  have he : (min j (N-j) : ℕ) / (N:ℝ) = min ((j:ℝ)/N) (1-(j:ℝ)/N) := by
    rw [Nat.cast_min, Nat.cast_sub hj, ← min_div_div_right (by positivity : 0 ≤ (N:ℝ)),
      sub_div, div_self hNr.ne']
  rw [show 2 * π * j / N / 2 = π * ((j:ℝ)/N) by ring]
  rw [mul_div_assoc, he]
  exact (by linarith : 4 * min ((j:ℝ)/N) (1-(j:ℝ)/N) ≤
    2 * Real.sin (π * ((j:ℝ)/N))).trans (le_abs_self _)

theorem node_ne_one {N j : ℕ} (hj : 0 < j) (hjN : j < N) : node N ^ j ≠ 1 := by
  have h : 0 < min j (N-j) := by omega
  have hN := hj.trans hjN
  have hp : 0 < ‖node N ^ j - 1‖ := lt_of_lt_of_le (by positivity) (node_chord hN hjN.le)
  exact sub_ne_zero.mp (norm_pos_iff.mp hp)

theorem node_inj {N x y : ℕ} (hx : x < N) (hy : y < N) (hxy : node N ^ x = node N ^ y) :
    x = y := by
  have hn : node N ≠ 0 := norm_ne_zero_iff.mp (by rw [node_norm]; exact one_ne_zero)
  have hlt : ∀ a b : ℕ, a < b → b < N → node N ^ a ≠ node N ^ b := by
    intro a b hab hb h
    apply node_ne_one (N:=N) (j:=b-a) (by omega) (by omega)
    apply mul_left_cancel₀ (pow_ne_zero a hn)
    rw [← pow_add, Nat.add_sub_of_le hab.le, h, mul_one]
  rcases lt_trichotomy x y with h|h|h
  · exact (hlt x y h hy hxy).elim
  · exact h
  · exact (hlt y x h hx hxy.symm).elim

theorem unit_mul_conj {z : ℂ} (hz : ‖z‖ = 1) : z * conj z = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]; simp

theorem node_delta {N x y : ℕ} (hx : x < N) (hy : y < N) :
    ∑ j ∈ range N, (node N ^ j)^x * conj ((node N ^ j)^y) =
      if x = y then (N:ℂ) else 0 := by
  let z := node N ^ x * conj (node N ^ y)
  have hN : 0 < N := Nat.zero_lt_of_lt hx
  have hz : z ^ N = 1 := by
    unfold z
    rw [mul_pow, ← map_pow, ← pow_mul, ← pow_mul, Nat.mul_comm x N,
      Nat.mul_comm y N, pow_mul, pow_mul, node_order hN]
    simp
  have he : z = 1 ↔ x = y := by
    have hu : node N ^ y * conj (node N ^ y) = 1 := unit_mul_conj (by simp [node_norm])
    constructor
    · intro e
      exact node_inj hx hy (mul_right_cancel₀
        (norm_ne_zero_iff.mp (by simp [node_norm] : ‖conj (node N ^ y)‖ ≠ 0)) (e.trans hu.symm))
    · rintro rfl
      exact hu
  calc
    _ = ∑ j ∈ range N, z^j := by
      refine sum_congr rfl fun j _ => ?_
      unfold z
      rw [mul_pow, ← map_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul,
        Nat.mul_comm x j, Nat.mul_comm y j]
    _ = _ := by
      by_cases h : x = y
      · simp [he.mpr h, h]
      · rw [ite_eq_right h]
        apply (mul_eq_zero.mp _).resolve_right (sub_ne_zero.mpr (mt he.mp h))
        rw [geom_sum_mul, hz, sub_self]

end RootSieve.Mask
