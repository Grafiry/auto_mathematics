import Ptwo.HighSharp

/-! A sufficient log-radius envelope for the common bilinear sieve. The
three pieces controlling the squared error need only affine functions
of the log endpoints and one log of the lower endpoint. -/
noncomputable section
open Real Finset
namespace Ptwo.High

def diagSlack (l u b c : ℝ) :=
  ((1-b)*(l-u)-c-9.08-Real.log u)/(1+b)

def slack (l u : ℝ) :=
  min ((u-l/2-18.52-Real.log u)/2)
    (min ((u/2-18.52-Real.log u)/3)
      (max (diagSlack l u (1/4) 8.7)
        (max (diagSlack l u (2/7) 6.76) (diagSlack l u (4/15) 7.64))))

def logK (r : ℝ) :=
  min (8.7 + (2*r)/4) (min (6.76 + 2*(2*r)/7) (7.64 + 4*(2*r)/15))

lemma kbound {r : ℝ} (hr : 0 ≤ r) : KBound (Real.exp r) (Real.exp (logK r)) := by
  simpa only [kEnvelope,Real.log_exp,logK] using kBound_envelope (Real.one_le_exp hr)

lemma logH {x : ℝ} (hx : 1 ≤ x) (hl : 21.75 ≤ L x) :
    L x - 0.001 ≤ Real.log (H x) ∧ Real.log (H x) ≤ L x := by
  have hh := Trig.H_pos hx
  have hx0 : 0 < x+1 := by linarith
  have hhigh : 500 ≤ H x := by
    have h : (2:ℝ)^10 ≤ x+1 := by
      calc
        _ ≤ (Real.exp 1)^10 := pow_le_pow_left₀ (by norm_num)
          (by linarith [Real.exp_one_gt_d9]) _
        _ = Real.exp (↑(10:ℕ)*1) := (Real.exp_nat_mul _ _).symm
        _ ≤ Real.exp (L x) := Real.exp_le_exp.mpr (by norm_num; linarith)
        _ = _ := Real.exp_log hx0
    unfold H
    norm_num at h
    linarith
  have h := Real.log_le_sub_one_of_pos (div_pos hx0 hh)
  rw [Real.log_div hx0.ne' hh.ne'] at h
  have hu : (x+1)/H x ≤ 1.001 := by
    rw [div_le_iff₀ hh]
    unfold H at *
    linarith
  exact ⟨by unfold L;linarith, Real.log_le_log hh (by unfold H;linarith)⟩

lemma exp_error (h u r k : ℝ) :
    bilErrorSq (Real.exp h) (Real.exp u) (Real.exp r) (Real.exp k) =
      12/u * (8 * Real.exp (2*r-2*(h-u)+k) +
        100000 * (Real.exp (2*(2*r-(h-u)) + h/2 - u) +
          Real.exp (2*(2*r-(h-u)) + 2*r + u/2 - h))) := by
  have he (v : ℝ) : Real.exp (2*v) = Real.exp v ^ 2 := by
    simpa using Real.exp_nat_mul v 2
  rw [bilErrorSq,Real.log_exp]
  simp only [Real.exp_add,Real.exp_sub,he,Real.exp_half]
  ring

lemma slack_budget {h l u r : ℝ} (hl : l-0.001 ≤ h)
    (hs : 2*r ≤ l-u+slack l u) :
    2*r-2*(h-u)+logK r ≤ -9.078-Real.log u ∧
    2*(2*r-(h-u)) + h/2 - u ≤ -18.517-Real.log u ∧
    2*(2*r-(h-u)) + 2*r + u/2 - h ≤ -18.517-Real.log u := by
  have hm : 2*r-(l-u) ≤ slack l u := by linarith
  rw [slack, le_min_iff,le_min_iff,le_max_iff,le_max_iff] at hm
  obtain ⟨h₁,h₂,h₃⟩ := hm
  refine ⟨?_,by linarith only [h₁,hl],by linarith only [h₂,hl]⟩
  have hq : logK r ≤ 8.7+2*r/4 := min_le_left _ _
  have h₇ : logK r ≤ 6.76+2*(2*r)/7 :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hf : logK r ≤ 7.64+4*(2*r)/15 :=
    (min_le_right _ _).trans (min_le_right _ _)
  unfold diagSlack at h₃
  rcases h₃ with h|h|h
  · rw [le_div_iff₀ (by norm_num)] at h
    linarith only [h,hq,hl]
  · rw [le_div_iff₀ (by norm_num)] at h
    linarith only [h,h₇,hl]
  · rw [le_div_iff₀ (by norm_num)] at h
    linarith only [h,hf,hl]

private lemma num_diag : 8 / Real.exp 9.768 ≤ 0.000462 := by
  have h := Bil.K.exp_lower 9 (by norm_num : (0:ℝ) ≤ 0.768)
  norm_num at h ⊢
  rw [div_le_iff₀ (Real.exp_pos _)]
  linarith

private lemma num_other : 100000 / Real.exp 19.207 ≤ 0.000459 := by
  have h := Bil.K.exp_lower 19 (by norm_num : (0:ℝ) ≤ 0.207)
  norm_num at h ⊢
  rw [div_le_iff₀ (Real.exp_pos _)]
  linarith

private lemma bound_piece {u A D c y : ℝ} (hu : 0 < u) (ha : 0 ≤ A)
    (hb : A / Real.exp D ≤ c) (hy : y ≤ -D - Real.log u) :
    A * Real.exp y ≤ c/u := by
  calc
    _ ≤ A * Real.exp (-D-Real.log u) := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hy) ha
    _ = A / Real.exp D / u := by
      rw [Real.exp_sub,Real.exp_neg,Real.exp_log hu]
      ring
    _ ≤ _ := div_le_div_of_nonneg_right hb hu.le

private lemma budget_num {u : ℝ} (hu : 100 ≤ u) :
    12/u * (0.000462/u+(0.000459/u+0.000459/u)) ≤ (0.13/(u+1))^2 := by
  have hu0 : 0 < u := by linarith
  have he : u+1 ≤ 1.01*u := by linarith
  field_simp
  nlinarith only [pow_le_pow_left₀ (by positivity) he 2,sq_nonneg u]

theorem budget {x u r : ℝ} (hx : 1 ≤ x) (hl : 21.75 ≤ L x) (hu : 100 ≤ u)
    (hs : 2*r ≤ L x-u+slack (L x) u) :
    bilErrorSq (H x) (Real.exp u) (Real.exp r) (Real.exp (logK r)) ≤ 2*(0.13/(u+1))^2 := by
  have hu0 : 0 < u := by linarith
  have hp := Trig.H_pos hx
  obtain ⟨hd,h₁,h₂⟩ := slack_budget (logH hx hl).1 hs
  have he := exp_error (Real.log (H x)) u r (logK r)
  rw [Real.exp_log hp] at he
  rw [he,mul_add 100000]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (budget_num hu) (by norm_num : (0:ℝ) ≤ 2))
  rw [mul_left_comm 2, mul_add 2, mul_add 2]
  have aux {A D c y : ℝ} (ha : 0 ≤ A) (hb : A / Real.exp D ≤ c)
      (hy : y ≤ -D+0.69-Real.log u) : A * Real.exp y ≤ 2*(c/u) := by
    have he : Real.exp 0.69 ≤ 2 := (Real.le_log_iff_exp_le (by norm_num : (0:ℝ) < 2)).mp
      (by linarith [Real.log_two_gt_d9])
    have hpiece := bound_piece hu0 ha hb (show y-0.69 ≤ -D-Real.log u by linarith)
    refine le_trans ?_ (mul_le_mul he hpiece (by positivity) (by norm_num))
    rw [← mul_assoc,mul_comm (Real.exp 0.69),mul_assoc,← Real.exp_add]
    exact le_of_eq (by rw [add_sub_cancel])
  exact mul_le_mul_of_nonneg_left
    (add_le_add (aux (by norm_num) num_diag (by linarith only [hd]))
      (add_le_add (aux (by norm_num) num_other (by linarith only [h₁]))
        (aux (by norm_num) num_other (by linarith only [h₂])))) (by positivity)

theorem slab_cost (hax : AxlerProduct) {x u r : ℝ} (hx : 1 ≤ x)
    (hl : 21.75 ≤ L x) (hu : 100 ≤ u) (hr : 0 ≤ r)
    (hs : 2*r ≤ L x-u+slack (L x) u) (y : ℕ → ℝ) :
    (∑ p ∈ group u, cost x p (Full.support r) y) ≤
      Full.halfNorm (Real.exp r) 0.2 (Full.support r) y * mass u :=
  sharp_group hax hx hu hr (Real.exp_pos _) (kbound hr) (budget hx hl hu hs) y

end Ptwo.High
