import Ptwo.EarlyModel

/-! Subtract the telescoping term before pricing a panel. The cancellation
of its 1/t part is exact even when t is very small. -/
noncomputable section
open Finset Real
namespace Ptwo.Early
open Gram Pack Fixed Calc

private lemma den_pos {s : Strip} (hs : S/2 < s.g) :
    0 < mulL 9999990000 s.g := by
  unfold mulL
  apply (Nat.le_div_iff_mul_le S_pos).mpr
  change 5000000000 < s.g at hs
  unfold S
  omega

private lemma algebra {t den g A T' ℓ E b : ℝ} (hT : 0 < T') (htl : t = T'/ℓ)
    (hden : 0 < den) (hdg : den ≤ beta*g)
    (hb : (T'-E)/T' ≤ b) (hA : A^2 = ℓ-E) :
    A^2/(beta*T'*g) ≤ (1/t-1+b)/den := by
  have he : (1/t-1)+(T'-E)/T' = A^2/T' := by
    rw [htl,one_div,inv_div,hA]
    field_simp
    ring
  rw [show beta*T'*g = T'*(beta*g) by ring, ← div_div, ← he]
  refine div_le_div₀ ?_ (add_le_add le_rfl hb) hden hdg
  exact (le_trans (by rw [he]; positivity) (add_le_add le_rfl hb))

private lemma discount_real {s : Strip} {l b k : ℕ} {t : ℝ} (hs : S/2 < s.g)
    (hl : 0 < l) (hlt : value l ≤ t)
    (hU : value (mulL 9999990000 s.g) ≤ eg) :
    (1/t-1)*(1/value (mulL 9999990000 s.g)-eg⁻¹) +
      (value b + value k)/value (mulL 9999990000 s.g) ≤ value (discount s l b k) := by
  let den := mulL 9999990000 s.g
  have hd : 0 < den := den_pos hs
  have hd₀ := pos hd
  have h₁ : 0 ≤ 1/value den - eg⁻¹ :=
    sub_nonneg.mpr (by rw [← one_div];exact one_div_le_one_div_of_le hd₀ hU)
  have h₂ : 1/t - 1 ≤ value (divU S l - S) := by
    apply le_trans _ (lower_sub _ _)
    rw [value_S]
    exact sub_le_sub_right ((one_div_le_one_div_of_le (pos hl) hlt).trans
      (by simpa using le_divU S hl)) _
  have h₃ : 1/value den - eg⁻¹ ≤ value (divU S den - 5614594700) := by
    apply le_trans _ (lower_sub _ _)
    rw [v_eg]
    exact sub_le_sub (by simpa using le_divU S hd) eg_inv_bounds.1.le
  unfold discount
  simp only [value_add]
  exact add_le_add ((mul_le_mul h₂ h₃ h₁ (nonneg _)).trans (le_mulU _ _))
    (by rw [← value_add];exact le_divU _ hd)

def debit (x : ℝ) (p : ℕ) (A : Finset ℕ) (g y : ℕ → ℝ) :=
  max (obj A g y-eg⁻¹*(1/l (L x) p-1)) 0

variable {v : Run} {x Z : ℝ} {p a b i : ℕ} {ρ : ℝ → ℝ}
  {A : Finset ℕ} {g y : ℕ → ℝ} (M : Mark v x Z p ρ A g)

namespace Mark
include M

lemma discount_bound (hr : Rosser23) (ha : AxlerProduct) (hd : Dickman ρ)
    (B : Band v x p a b)
    (hmin : ∀ y', Feasible A (active A Z p) (head x p) y' → obj A g y ≤ obj A g y') :
    let s := strip v a b
    debit x p A g y ≤ value (discount s a (bias v a) (innerSum s (level s v.fine))) := by
  intro s
  let k := innerSum s (level s v.fine)
  let den := mulL 9999990000 s.g
  have hdn : 0 < den := den_pos B.min
  have hden : value den ≤ beta*value s.g := by
    simpa only [v_beta] using mulL_le 9999990000 s.g
  have hr₀ := (M.fit B).g_le hd
  have hg : value den ≤ beta*cumulative ρ (scaleZ v x p) :=
    hden.trans (mul_le_mul_of_nonneg_left hr₀ beta_pos.le)
  have hU : value den ≤ eg := by
    apply hg.trans
    exact (mul_le_mul_of_nonneg_left (hd.jcap _) beta_pos.le).trans
      (mul_le_of_le_one_left eg_pos.le (by norm_num [beta]))
  have H := (M.model B hr ha hd).charge hd hr ha (sqrt_nonneg _)
  obtain ⟨y',hy',ho⟩ := H
  have hb := M.valid.bias_le hr ha M.member B.lower B.pos
  apply max_le _ (nonneg _)
  apply le_trans _ (discount_real B.min B.ap B.lower hU)
  have he := (M.model B hr ha hd).input.mass
  rw [he] at ho
  have h₁ : obj A g y ≤ (head x p)^2/(beta*T p*cumulative ρ (scaleZ v x p)) + value k/value den :=
    (hmin y' hy').trans (ho.trans (add_le_add le_rfl
      (div_le_div_of_nonneg_left (nonneg k) (pos hdn) hden)))
  have h₄ := algebra (T_pos p) (show l (L x) p = T p/L x from rfl)
    (pos hdn) hg hb M.head_sq
  apply le_trans (sub_le_sub_right (h₁.trans (add_le_add h₄ le_rfl)) _)
  exact le_of_eq (by ring)

end Mark
end Ptwo.Early
