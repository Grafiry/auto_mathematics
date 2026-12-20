import Ptwo.FullMesh

/-!
# Polynomial majorants and minorants on a mesh cell

For the cubic minorant the exact numerator of the residual is
u²(2u−1)²/9. For the square-root majorant use
2√z ≥ 3z−z² on [0,1]. The required moments have degrees 0,1,2,3,6,9.
-/

noncomputable section
open Real Finset Ptwo.Fixed
namespace Ptwo.Full.Table

variable {r : ℝ} {b p d : ℕ}

theorem lower_poly {u : ℝ} (hu : 0 ≤ u) :
    1-u+8/9*u^2-4/9*u^3 ≤ 1/(1+u) := by
  rw [le_div_iff₀ (by positivity)]
  nlinarith only [sq_nonneg (u*(2*u-1))]

theorem upper_poly {u : ℝ} (hu : 0 ≤ u) : 1/(1+u) ≤ 1-u+u^2 := by
  rw [div_le_iff₀ (by positivity)]
  nlinarith only [pow_nonneg hu 3]

theorem upper_half_poly {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) :
    1/(1+0.2*Real.sqrt u) ≤ 1 - u/4 + u^2/12 := by
  have hs := sq_sqrt hu
  have hn := sqrt_nonneg u
  have ht : Real.sqrt u ≤ 1 := (sqrt_le_iff.mpr ⟨zero_le_one,by simpa using hu'⟩)
  calc
    _ ≤ 1 - Real.sqrt u/6 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith only [mul_nonneg hn (sub_nonneg.mpr ht)]
    _ ≤ _ := by
      have hp := mul_nonneg (mul_nonneg hn (by linarith : 0 ≤ Real.sqrt u+2))
        (sq_nonneg (Real.sqrt u-1))
      nlinarith only [hp,hs,congrArg (fun t => t^2) hs]

theorem kernel_cubic_real (hd : 0 < d) (c r : ℝ) :
    kernel 3 c r (log d) = 1/(1+c*((d:ℝ)/exp r)^3) := by
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  rw [kernel,show (3:ℝ) = ↑(3:ℕ) by norm_num,exp_nat_mul,exp_sub,exp_log hd']

theorem kernel_half_real (hd : 0 < d) (c r : ℝ) :
    kernel (1/2) c r (log d) = 1/(1+c*Real.sqrt ((d:ℝ)/exp r)) := by
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  rw [kernel,show 1/2*(log d-r) = (log d-r)/2 by ring,exp_half,exp_sub,exp_log hd']

namespace Mesh
variable (h : Mesh r b p)
include h

theorem cubic_left (hd : d ∈ Icc 1 (p/b)) (c : ℝ) (hc : 0 ≤ c) :
    1/(1+c*((b:ℝ)*d/p)^3) ≤ kernel 3 c r (log d) := by
  obtain ⟨_,_,_,_,hu⟩ := h.atom_range hd
  rw [kernel_cubic_real (mem_Icc.mp hd).1]
  gcongr

theorem cubic_low_atom (hd : d ∈ Icc 1 (p/b)) :
    let z := (b:ℝ)*d/p
    1 + 2048/5625*z^6 - (16/25*z^3 + 16384/140625*z^9) ≤ kernel 3 0.64 r (log d) := by
  intro z
  refine le_trans ?_ (h.cubic_left hd _ (by norm_num : (0:ℝ) ≤ 0.64))
  refine le_trans ?_ (lower_poly (show 0 ≤ 0.64*z^3 by unfold z; positivity))
  exact le_of_eq (by ring)

theorem cubic_high_atom (hd : d ∈ Icc 1 (p/b)) :
    let z := (b:ℝ)*d/(p+1)
    kernel 3 0.546 r (log d) ≤ 1 + 74529/250000*z^6 - 273/500*z^3 := by
  intro z
  obtain ⟨_,_,_,hl,_⟩ := h.atom_range hd
  rw [kernel_cubic_real (mem_Icc.mp hd).1]
  refine le_trans ?_ ((upper_poly (show 0 ≤ 0.546*z^3 by unfold z; positivity)).trans_eq (by ring))
  unfold z
  gcongr

theorem half_low_atom (hd : d ∈ Icc 1 (p/b)) :
    5/6 ≤ kernel (1/2) 0.2 r (log d) := by
  have hde := (h.atom_range hd).2.1
  have hl : Real.sqrt ((d:ℝ)/exp r) ≤ 1 :=
    (sqrt_le_iff.mpr ⟨zero_le_one, by simpa using (div_le_one (exp_pos r)).mpr hde⟩)
  rw [kernel_half_real (mem_Icc.mp hd).1,le_div_iff₀ (by positivity)]
  linarith only [hl]

theorem half_high_atom (hd : d ∈ Icc 1 (p/b)) :
    let z := (b:ℝ)*d/(p+1)
    kernel (1/2) 0.2 r (log d) ≤ 1 + 1/12*z^2 - 1/4*z^1 := by
  intro z
  obtain ⟨_,hde,_,hl,_⟩ := h.atom_range hd
  have hz : z ≤ 1 := hl.trans ((div_le_one (exp_pos _)).mpr hde)
  rw [kernel_half_real (mem_Icc.mp hd).1]
  refine le_trans ?_ ((upper_half_poly (by unfold z; positivity) hz).trans_eq (by ring))
  unfold z
  gcongr

end Mesh
end Ptwo.Full.Table
