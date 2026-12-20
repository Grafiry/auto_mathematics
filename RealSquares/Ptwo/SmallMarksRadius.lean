import Ptwo.SmallMarksLoss

/-! Radius, shift and exponential loss for the small-prime regime. -/

noncomputable section
open Real Finset
namespace Ptwo.SmallMarks

structure Budget (x Z a : ℝ) : Prop where
  hx : 1 ≤ x
  hl : 21.75 ≤ L x
  hz : 3 ≤ Z
  ha : 0 < a
  height : lam * T Z + 20 ≤ L x
  room : lam * T Z + 2*log 2 + lam*a*L x ≤ L x
  small : eps x a (T Z) ≤ 1/2

variable {x Z a u v : ℝ} {p : ℕ}

theorem H_positive (hx : 1 ≤ x) : 0 < H x := by unfold H; linarith

theorem radius_pos (hx : 1 ≤ x) (hp : p.Prime) : 0 < radius x p := by
  have := H_positive hx
  have := prime_gt hp
  unfold radius
  positivity

theorem radius_sq (hx : 1 ≤ x) (_hp : p.Prime) :
    radius x p ^ 2 = 2*H x/p := by
  have := H_positive hx
  exact sq_sqrt (by positivity)

theorem radius_lt (hx : 1 ≤ x) (hp : p.Prime) :
    radius x p < exp (L x/2) := by
  have hH := H_positive hx
  have hp' : 2 ≤ (p:ℝ) := by exact_mod_cast hp.two_le
  rw [exp_half, L, exp_log (by linarith : 0 < x+1), radius]
  refine sqrt_lt_sqrt (by positivity) ?_
  calc
    _ ≤ H x := (div_le_iff₀ (by linarith : 0 < (p:ℝ))).mpr
      (by nlinarith only [hH,hp'])
    _ < _ := by unfold H; linarith

theorem radius_log (hx : 1 ≤ x) (hp : p.Prime) :
    L x - log p ≤ 2*log (radius x p) := by
  have hH := H_positive hx
  have hp' := zero_lt_one.trans (prime_gt hp)
  have h : x+1 ≤ 2*H x := by unfold H; linarith
  rw [radius,log_sqrt (by positivity), mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),
    log_div (by positivity) hp'.ne']
  exact sub_le_sub_right (log_le_log (by linarith : 0 < x+1) h) _

theorem eps_mono (hl : 0 ≤ L x) (ha : 0 < a) (hu : 0 < u) (huv : u ≤ v) :
    eps x a u ≤ eps x a v :=
  exp_le_exp.mpr (sub_le_sub_left (div_le_div_of_nonneg_left (mul_nonneg ha.le hl) hu huv) _)

theorem eps_pos (x a u : ℝ) : 0 < eps x a u := exp_pos _

namespace Budget
variable (h : Budget x Z a)
include h

theorem Lpos : 0 < L x := by linarith only [h.hl]

omit h in
theorem Tle (hp : p ∈ below Z) : T p ≤ T Z := T_mono (mem_below.mp hp).1.le

theorem log_bound (hs : CellMass.ShiftOK) (hp : p ∈ below Z) :
    log p + 20 ≤ L x := by
  by_cases hp₃ : 3 ≤ p
  · have hh := (hs p (mem_below.mp hp).2 hp₃).trans
      (mul_le_mul_of_nonneg_left (Tle hp) CellMass.lam_pos.le)
    linarith only [h.height,hh]
  · have h₂ : p = 2 := by have := (mem_below.mp hp).2.two_le; omega
    rw [h₂, Nat.cast_ofNat]
    linarith only [h.hl,log_two_lt_d9]

theorem radius_big (hs : CellMass.ShiftOK) (hp : p ∈ below Z) :
    10 ≤ log (radius x p) := by
  linarith only [h.log_bound hs hp,radius_log h.hx (mem_below.mp hp).2]

theorem scale (hs : CellMass.ShiftOK) (hp : p ∈ below Z) (hp₃ : 3 ≤ p) :
    a*L x / T p ≤ texp (T p) * (log (radius x p)-log 2) := by
  have ht := T_pos p
  have hlam := CellMass.lam_pos
  have hh := (hs p (mem_below.mp hp).2 hp₃).trans
    (mul_le_mul_of_nonneg_left (Tle hp) hlam.le)
  unfold texp
  field_simp
  linarith only [hh,h.room,radius_log h.hx (mem_below.mp hp).2]

theorem eps_le (hp : p ∈ below Z) : eps x a (T p) ≤ 1/2 :=
  (eps_mono h.Lpos.le h.ha (T_pos _) (Tle hp)).trans h.small

end Budget

theorem budget_wide (hx : 1 ≤ x) (hl : 21.75 ≤ L x) (hz : 3 ≤ Z)
    (ht : T Z ≤ 0.05*L x) : Budget x Z 0.88 := by
  refine ⟨hx,hl,hz,by norm_num,?_,?_,?_⟩
  · unfold lam; linarith only [hl,ht]
  · unfold lam; linarith only [hl,ht,log_two_lt_d9]
  · have hT := T_pos Z
    have he : eps x 0.88 (T Z) ≤ exp (-11) := by
      unfold eps
      rw [exp_le_exp, sub_le_comm, le_div_iff₀ hT]
      linarith only [ht,hT]
    refine he.trans ?_
    rw [exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith only [add_one_le_exp 11])

theorem budget_large (hx : 1 ≤ x) (hl : 600 ≤ L x) (hz : 3 ≤ Z)
    (ht : T Z ≤ 0.0300004*L x) : Budget x Z 0.96 := by
  refine ⟨hx,by linarith,hz,by norm_num,?_,?_,?_⟩
  · unfold lam; linarith only [hl,ht]
  · unfold lam; linarith only [hl,ht,log_two_lt_d9]
  · have hT := T_pos Z
    have he : eps x 0.96 (T Z) ≤ exp (-25) := by
      unfold eps
      rw [exp_le_exp, sub_le_comm, le_div_iff₀ hT]
      linarith only [ht,hT]
    refine he.trans ?_
    rw [exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith only [add_one_le_exp 25])

end Ptwo.SmallMarks
