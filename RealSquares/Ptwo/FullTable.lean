import Ptwo.FullTableLimits
import Ptwo.FullTableVerified

/-! The fine grid below 64 and the integer grid from 64 to 32768. -/

noncomputable section
open Real
namespace Ptwo.Full.Table

private theorem cover {r : ℝ} (hr : 0 ≤ r) {b e m : ℕ} (hb : 0 < b) (he : b = 2^e)
    (hm : m ≤ 32768) (hcheck : audit b e 64 m 1 0 init = true)
    (hl : 64 ≤ b*exp r) (hu : b*exp r < ((m+1:ℕ):ℝ)) : Certified r := by
  let p := ⌊b*exp r⌋₊
  have h₀ : 0 ≤ b*exp r := by positivity
  have hp : 64 ≤ p := Nat.le_floor (by simpa using hl)
  have hp' : p ≤ m := Nat.lt_succ_iff.mp ((Nat.floor_lt h₀).mpr hu)
  have hp₀ : 0 < p := by omega
  have hhi : b*exp r < ((p+1:ℕ):ℝ) := by
    rw [Nat.cast_add,Nat.cast_one]
    exact Nat.lt_floor_add_one _
  have hh : Mesh r b p := ⟨hr,hb,hp₀,Nat.floor_le h₀,hhi,
    (Nat.div_le_self _ _).trans (hp'.trans hm)⟩
  exact certified hh he (pass_of_check hb hcheck p hp₀ hp' hp)

theorem all_small {r : ℝ} (hr : 0 ≤ r) (hu : exp r < 32768) : Certified r := by
  rcases lt_or_ge (exp r) 64 with h|h
  · refine cover hr (by decide) (by decide) (by decide) fine_verified ?_ ?_
    · norm_num
      exact hr
    · norm_num
      linarith only [h]
  · exact cover hr (by decide) (by decide) (by decide) coarse_verified
      (by simpa using h) (by simpa using hu)

end Ptwo.Full.Table
