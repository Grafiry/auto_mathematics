import Ptwo.MomentODE
import Ptwo.MPoly
import Ptwo.DickEstimate

/-! A comparison principle for the equation with coefficient 3/2.
Use a single polynomial barrier on all subintervals. -/
noncomputable section
open Set Real
namespace Ptwo.MTable

def barrier (x : ℝ) := 16384*x^2 + 40*x^3
def speed (x : ℝ) := 32768*x + 120*x^2

lemma barrier_deriv (a u : ℝ) :
    HasDerivAt (fun t => barrier (a+t)) (speed (a+u)) u := by
  have hd := (hasDerivAt_id' u).const_add a
  convert! ((hd.pow 2).const_mul 16384).add ((hd.pow 3).const_mul 40) using 1
  unfold speed
  norm_num
  ring

lemma barrier_mono : MonotoneOn barrier (Ici 0) := by
  intro a ha b _ h
  have ha' : 0 ≤ a := ha
  unfold barrier
  gcongr

lemma barrier_slack {x : ℝ} (hx : 32 ≤ x) :
    7750000 + 2*x^2 + (if 512 ≤ x then barrier x else 0)
      ≤ x*speed x - 1.5*barrier x := by
  unfold speed barrier
  have h₂ : 1024 ≤ x^2 := by nlinarith only [hx]
  split
  · rename_i h
    nlinarith only [mul_le_mul_of_nonneg_right h (sq_nonneg x),pow_le_pow_left₀ (by norm_num) h 2]
  · nlinarith only [mul_le_mul_of_nonneg_right hx (sq_nonneg x),h₂]

lemma pow_phase {a t : ℝ} (h : 0 < a+t) :
    HasDerivAt (fun s => (a+s)*√(a+s)) (1.5*√(a+t)) t := by
  have hd := (hasDerivAt_id' t).const_add a
  have hp := Real.sqrt_pos_of_pos h
  convert! hd.mul ((Real.hasDerivAt_sqrt h.ne').comp t hd) using 1
  simp only [Function.comp_apply]
  field_simp
  nlinarith only [Real.sq_sqrt h.le]

lemma nonpos {a : ℝ} (ha : 0 < a) {f : ℝ → ℝ} (hc : Continuous f)
    (hf : ∀ t ∈ Ioo (0:ℝ) 1, ∃ v : ℝ, HasDerivAt f v t ∧ (a+t)*v ≤ 1.5*f t)
    (h₀ : f 0 ≤ 0) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : f t ≤ 0 := by
  let g (s : ℝ) := f s / ((a+s)*√(a+s))
  have hp (s : ℝ) (hs : 0 ≤ s) : 0 < a+s := by positivity
  have hn (s : ℝ) (hs : 0 ≤ s) : 0 < (a+s)*√(a+s) :=
    mul_pos (hp s hs) (Real.sqrt_pos_of_pos (hp s hs))
  have hg : ContinuousOn g (Icc (0:ℝ) 1) :=
    hc.continuousOn.div (by fun_prop) (fun _ h => (hn _ h.1).ne')
  have hd : ∀ s ∈ interior (Icc (0:ℝ) 1), ∃ v : ℝ, HasDerivAt g v s ∧ v ≤ 0 := by
    rw [interior_Icc]
    intro s hs
    obtain ⟨v,hv,hv'⟩ := hf s hs
    refine ⟨_,hv.div (pow_phase (hp _ hs.1.le)) (hn s hs.1.le).ne',?_⟩
    apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
    nlinarith only [mul_le_mul_of_nonneg_right hv' (sqrt_nonneg (a+s))]
  have hm : AntitoneOn g (Icc (0:ℝ) 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) hg
    · intro s hs
      obtain ⟨v,hv,_⟩ := hd s hs
      exact hv.differentiableAt.differentiableWithinAt
    · intro s hs
      obtain ⟨v,hv,hv'⟩ := hd s hs
      rwa [hv.deriv]
  have hh := (hm (left_mem_Icc.mpr zero_le_one) ht ht.1).trans
    (div_nonpos_of_nonpos_of_nonneg h₀ (hn 0 le_rfl).le)
  simpa only [zero_mul] using (div_le_iff₀ (hn t ht.1)).mp hh

lemma bound_on_cell {a : ℝ} (ha : 0 < a) {f : ℝ → ℝ} (hc : Continuous f)
    (hf : ∀ t ∈ Ioo (0:ℝ) 1, ∃ v : ℝ, HasDerivAt f v t ∧
      |(a+t)*v-1.5*f t| ≤ (a+t)*speed (a+t) - 1.5*barrier (a+t))
    (h₀ : |f 0| ≤ barrier a) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    |f t| ≤ barrier (a+t) := by
  have hb : Continuous (fun s => barrier (a+s)) := by unfold barrier; fun_prop
  rw [abs_le] at h₀ ⊢
  constructor
  · suffices -f t - barrier (a+t) ≤ 0 by linarith
    apply nonpos ha (hc.neg.sub hb) _ _ ht
    · intro s hs
      obtain ⟨v,hv,hv'⟩ := hf s hs
      refine ⟨_,hv.neg.sub (barrier_deriv a s),?_⟩
      simp only [Pi.sub_apply,Pi.neg_apply]
      linarith only [(abs_le.mp hv').1]
    · simp only [Pi.sub_apply,Pi.neg_apply,add_zero]
      linarith only [h₀.1]
  · suffices f t - barrier (a+t) ≤ 0 by linarith
    apply nonpos ha (hc.sub hb) _ _ ht
    · intro s hs
      obtain ⟨v,hv,hv'⟩ := hf s hs
      refine ⟨_,hv.sub (barrier_deriv a s),?_⟩
      simp only [Pi.sub_apply]
      linarith only [(abs_le.mp hv').2]
    · simp only [Pi.sub_apply,add_zero]
      linarith only [h₀.2]

end Ptwo.MTable
