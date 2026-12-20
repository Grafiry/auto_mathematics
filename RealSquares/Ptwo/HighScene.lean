import Ptwo.HighCells
import Ptwo.Fixed
import Ptwo.FullPriceDefs

/-! Closed parameter cells. The four normalized endpoints and the ceiling
are in millionths. The lower bound on Z is an unscaled positive integer. -/
open Finset Real
namespace Ptwo.High

structure Scene where
  lo : ℕ
  hi : ℕ
  amin : ℕ
  amax : ℕ
  pmin : ℕ
  ceiling : ℕ
  deriving Repr, DecidableEq

structure Mesh where
  first : ℕ
  last : ℕ
  rows : ℕ
  cuts : ℕ
  inner : ℕ
  deriving Repr, DecidableEq

noncomputable section

structure Applies (s : Scene) (x Z : ℝ) : Prop where
  hx : 1 ≤ x
  hl : 21.75 ≤ L x
  lo : (s.lo:ℝ) / 1000000 ≤ 1 / L x
  hi : 1 / L x ≤ (s.hi:ℝ) / 1000000
  amin : (s.amin:ℝ) / 1000000 ≤ T Z / L x
  amax : T Z / L x ≤ (s.amax:ℝ) / 1000000
  pmin : (s.pmin:ℝ) ≤ Z
  zp : 37 ≤ s.pmin

/-- The final high-mark bill in each scene. -/
def Result (s : Scene) : Prop :=
  ∀ x Z : ℝ, Applies s x Z →
    ∃ (A : ℕ → Finset ℕ) (y : ℕ → ℕ → ℝ),
      (∀ p ∈ below (x+1) \ below (Real.exp (0.35 * L x)), Permit x Z p (A p) (y p)) ∧
      (∑ p ∈ below (x+1) \ below (Real.exp (0.35 * L x)), cost x p (A p) (y p)) ≤
        (s.ceiling:ℝ) / 1000000

end

open Fixed

def micro (n : ℕ) := n * 10000
def Scene.h0 (s : Scene) := micro s.lo
def Scene.h1 (s : Scene) := micro s.hi
def Scene.a0 (s : Scene) := micro s.amin
def Scene.a1 (s : Scene) := micro s.amax
def Scene.logUpper (s : Scene) := if 5450 ≤ s.hi then 5 else if 2300 ≤ s.hi then 6 else 7

theorem micro_value (n : ℕ) : value (micro n) = (n:ℝ)/1000000 := by
  simp only [micro,value,S,Nat.cast_mul,Nat.cast_ofNat]
  ring

namespace Applies
variable {s : Scene} {x Z : ℝ} (h : Applies s x Z)
include h
theorem lpos : 0 < L x := by linarith [h.hl]
theorem z37 : 37 ≤ Z := le_trans (by exact_mod_cast h.zp) h.pmin
theorem zpos : 0 < Z := by linarith [h.z37]
theorem h_lower : value s.h0 ≤ 1/L x := by rw [Scene.h0,micro_value]; exact h.lo
theorem h_upper : 1/L x ≤ value s.h1 := by rw [Scene.h1,micro_value]; exact h.hi
theorem a_lower : value s.a0 ≤ T Z / L x := by rw [Scene.a0,micro_value]; exact h.amin
theorem a_upper : T Z / L x ≤ value s.a1 := by rw [Scene.a1,micro_value]; exact h.amax
theorem h_upper_pos : 0 < value s.h1 := (one_div_pos.mpr h.lpos).trans_le h.h_upper
end Applies

end Ptwo.High
