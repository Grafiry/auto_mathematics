import Ptwo.SmallMarksRadius

/-!
# Selecting local coefficients at a small marked prime

The unconditioned minimizer on the truncated support has the exact
required base. Its weighted quadratic objective is the local norm.
-/

noncomputable section
open Real Finset
namespace Ptwo.SmallMarks

structure Permit (x : ℝ) (p : ℕ) (S : Finset ℕ) (y : ℕ → ℝ) : Prop where
  support : ∀ d ∈ S, Squarefree d ∧ (d:ℝ) < exp (L x/2) ∧ ∀ q ∈ d.primeFactors, q < p
  nonneg : 0 ≤ base S y
  head : (base S y)^2 = L x

def basic (x : ℝ) (p : ℕ) := L x * (V p / p)
def excess (x a : ℝ) (p : ℕ) := 2*basic x p * eps x a (T p)

variable {x a Z R : ℝ} {p d : ℕ} {S : Finset ℕ}

theorem weights_pos (hR : 0 < R) (hd : Squarefree d) : 0 < weights R d := by
  have hφ : 0 < (d.totient:ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero hd.ne_zero)
  unfold weights
  positivity

theorem row_exact (hR : 0 < R) (hr : 10 ≤ log R) : rowConst R = 0.546 := by
  have h₁ := (le_log_iff_exp_le hR).mp hr
  have h₂ := (le_log_iff_exp_le hR).mp (show 3 ≤ log R by linarith)
  simp [rowConst,not_lt.mpr h₁,not_lt.mpr h₂]

theorem obj_local (R : ℝ) (S : Finset ℕ) (y : ℕ → ℝ) :
    Gram.obj S (weights R) y = localNorm R 0.546 S y := by
  refine sum_congr rfl fun d _ => ?_
  rw [weights,one_div,div_inv_eq_mul]
  ring

theorem select_weights (hloc : LocalBound) (hx : 1 ≤ x) (hl : 0 ≤ L x) (hp : p.Prime)
    (hr : 10 ≤ log (radius x p)) (hone : 1 ∈ S)
    (hs : ∀ d ∈ S, Squarefree d ∧ (d:ℝ) ≤ radius x p ∧ ∀ q ∈ d.primeFactors, q < p) :
    ∃ y, Permit x p S y ∧ cost x p S y ≤ L x / Gram.G S (weights (radius x p)) / p := by
  have hR := radius_pos hx hp
  have hR₁ : 1 ≤ radius x p := by
    exact (one_le_exp (by norm_num : (0:ℝ) ≤ 10)).trans ((le_log_iff_exp_le hR).mp hr)
  obtain ⟨y,hy,he,_⟩ := Gram.unconstrained hone
    (fun d hd => weights_pos hR (hs d hd).1) (sqrt_nonneg (L x))
  refine ⟨y, ⟨?_,hy.symm ▸ sqrt_nonneg _,by rw [hy,sq_sqrt hl]⟩, ?_⟩
  · intro d hd
    exact ⟨(hs d hd).1, (hs d hd).2.1.trans_lt (radius_lt hx hp), (hs d hd).2.2⟩
  · have h := hloc x p (radius x p) S y hx hp.pos hR₁ (radius_sq hx hp).le
      (fun d hd => ⟨(hs d hd).1,(hs d hd).2.1⟩)
    rw [row_exact hR hr, ← obj_local, he, sq_sqrt hl] at h
    exact h

private theorem price_bound {G : ℝ} (hl : 0 ≤ L x) (he : eps x a (T p) ≤ 1/2)
    (hg : eg*T p * (1-eps x a (T p)) ≤ G) :
    L x / G / p ≤ basic x p + excess x a p := by
  have hv := eg_pos
  have ht := T_pos p
  have hd : 0 < 1-eps x a (T p) := by linarith
  have he' : 1/(1-eps x a (T p)) ≤ 1+2*eps x a (T p) := by
    rw [div_le_iff₀ hd]
    nlinarith only [he,eps_pos x a (T p)]
  calc
    _ ≤ L x / (eg*T p * (1-eps x a (T p))) / p :=
      div_le_div_of_nonneg_right (div_le_div_of_nonneg_left hl (by positivity) hg)
        (Nat.cast_nonneg _)
    _ = basic x p * (1/(1-eps x a (T p))) := by
      unfold basic V
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    _ ≤ basic x p * (1+2*eps x a (T p)) := by
      apply mul_le_mul_of_nonneg_left he'
      unfold basic V
      positivity
    _ = _ := by unfold excess; ring

theorem choose_odd (hloc : LocalBound) (hs : CellMass.ShiftOK) (h : Budget x Z a)
    (hp : p ∈ below Z) (hp₃ : 3 ≤ p) :
    ∃ S y, Permit x p S y ∧ cost x p S y ≤ basic x p + excess x a p := by
  have hpr := (mem_below.mp hp).2
  have hr := h.radius_big hs hp
  have hR := radius_pos h.hx hpr
  have hR₁ : 1 ≤ radius x p :=
    (one_le_exp (by norm_num : (0:ℝ) ≤ 10)).trans ((le_log_iff_exp_le hR).mp hr)
  obtain ⟨A,hA⟩ := products_exist hs hp₃
  have hone : 1 ∈ truncate A (radius x p) :=
    mem_filter.mpr ⟨hA.one,by simpa using hR₁⟩
  obtain ⟨y,hy,hcost⟩ := select_weights hloc h.hx h.Lpos.le hpr hr hone fun d hd => by
    obtain ⟨hd,hd'⟩ := mem_filter.mp hd
    exact ⟨hA.sf _ hd,hd',hA.earlier _ hd⟩
  exact ⟨_,y,hy,hcost.trans (price_bound h.Lpos.le (h.eps_le hp)
    (truncated_mass hA hp₃ hR (h.scale hs hp hp₃)))⟩

end Ptwo.SmallMarks
