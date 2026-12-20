import Ptwo.DickVerify
import Ptwo.Dickman

/-! Kernel-checked bounds on the defect of the differential equation. -/
noncomputable section
open Set
namespace Ptwo.DickTable

def c (r k : ℕ) : ℝ := val r k
def poly (r : ℕ) (u : ℝ) :=
  c r 0 + c r 1 * u - c r 2 * u^2 + c r 3*u^3 - c r 4*u^4 + c r 5*u^5

def dp (r : ℕ) (u : ℝ) :=
  c r 1 - 2*c r 2*u + 3*c r 3*u^2 - 4*c r 4*u^3 + 5*c r 5*u^4

theorem dpoly (r : ℕ) (u : ℝ) : HasDerivAt (poly r) (dp r u) u := by
  have h := hasDerivAt_id' u
  have h₁ := (h.const_mul (c r 1)).const_add (c r 0)
  have h₂ := (h.pow 2).const_mul (c r 2)
  have h₃ := (h.pow 3).const_mul (c r 3)
  have h₄ := (h.pow 4).const_mul (c r 4)
  have h₅ := (h.pow 5).const_mul (c r 5)
  convert! ((((h₁.sub h₂).add h₃).sub h₄).add h₅) using 1
  unfold dp
  norm_num
  ring

lemma first_eq {i r : ℕ} (h : first i r = true) (u : ℝ) :
    poly r u = 2^58 * (((i:ℝ)+u)/512) := by
  simp only [first,Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨h₀,h₁⟩,h₂⟩,h₃⟩,h₄⟩,h₅⟩ := h
  simp only [poly,c,h₀,h₁,h₂,h₃,h₄,h₅]
  push_cast
  ring

lemma join_eq {r b : ℕ} (h : join r b = true) :
    poly r 0 = poly b 1 := by
  have he : c r 0 + c b 2 + c b 4 = c b 0 + c b 1 + c b 3 + c b 5 := by
    unfold join at h
    unfold c
    exact_mod_cast (beq_iff_eq.mp h)
  unfold poly
  linarith only [he]

private lemma close_le {a b : ℕ} (h : close a b = true) : |(a:ℝ)-b| ≤ 32768 := by
  simp only [close,Bool.and_eq_true,decide_eq_true_eq] at h
  have ha : (a:ℝ) ≤ b+32768 := by exact_mod_cast h.1
  have hb : (b:ℝ) ≤ a+32768 := by exact_mod_cast h.2
  exact abs_sub_le_iff.mpr ⟨by linarith,by linarith⟩

private lemma defect_abs {u a b c d e f : ℝ} (hu : u ∈ Icc (0:ℝ) 1)
    (ha : |a| ≤ 32768) (hb : |b| ≤ 32768) (hc : |c| ≤ 32768)
    (hd : |d| ≤ 32768) (he : |e| ≤ 32768) (hf : |f| ≤ 32768) :
    |a + b*u + c*u^2 + d*u^3 + e*u^4 + f*u^5| ≤ 1*512^2 := by
  have ht {z B : ℝ} (hz : |z| ≤ B) (i : ℕ) : |z*u^i| ≤ B := by
    rw [abs_mul,abs_pow,abs_of_nonneg hu.1]
    exact (mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ hu.1 hu.2)).trans hz
  have hs {x y X Y : ℝ} (hx : |x| ≤ X) (hy : |y| ≤ Y) :
      |x+y| ≤ X+Y := (abs_add_le _ _).trans (add_le_add hx hy)
  apply le_trans (hs (hs (hs (hs (hs ha (by simpa using ht hb 1)) (ht hc 2))
    (ht hd 3)) (ht he 4)) (ht hf 5))
  norm_num

theorem residual_bound {i r b : ℕ} (h : residual i r b = true)
    {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) :
    |((i:ℝ)+u) * dp r u - poly r u + poly b u| ≤ 1*512^2 := by
  simp only [residual,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨h₀,h₁⟩,h₂⟩,h₃⟩,h₄⟩,h₅⟩ := h
  have hlast : |4*c r 5+c b 5| ≤ 32768 := by
    unfold c
    rw [abs_of_nonneg (by positivity)]
    exact_mod_cast h₅
  have hr := defect_abs hu (close_le h₀) (close_le h₁) (close_le h₂)
    (close_le h₃) (close_le h₄) hlast
  push_cast at hr
  refine le_trans (le_of_eq ?_) hr
  congr 1
  unfold dp poly c
  ring

lemma checked_first {i : ℕ} (hi : i < 512) (u : ℝ) :
    poly (raw i) u = 2^58*(((i:ℝ)+u)/512) := by
  apply first_eq
  simpa only [check,ite_eq_left hi] using ok (show i < 8192 by omega)

lemma checked_step {i : ℕ} (hi : 512 ≤ i) (hi' : i < 8192) :
    poly (raw i) 0 = poly (raw (i-1)) 1 ∧
    ∀ u ∈ Icc (0:ℝ) 1,
      |((i:ℝ)+u)*dp (raw i) u - poly (raw i) u + poly (raw (i-512)) u| ≤ 1*512^2 := by
  have h := ok hi'
  simp only [check,ite_eq_right (not_lt.mpr hi), Bool.and_eq_true] at h
  exact ⟨join_eq h.1,fun _ hu => residual_bound h.2 hu⟩

end Ptwo.DickTable
