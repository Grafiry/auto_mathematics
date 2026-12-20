import Ptwo.GramGroup

/-!
# Coarse certificates for the finite Gram bound

The three products by C and the updates d ↦ T(Cd) agree exactly
with the program's even/odd evaluation of the six powers. The
alternative single-sided residual check is also evaluated on the
coarse groups.
-/

noncomputable section
open Finset
namespace Ptwo.Gram

def coarseSix (I B : Finset ℕ) (b : ℕ → ℕ) (t D : ℕ → ℝ) (C : ℕ → ℕ → ℝ) (η : ℝ) :=
  let T := groupSum I b t
  let d₀ := groupSum I b (scaled t D)
  let z₀ := applyC B C d₀
  let d₁ := scaled T z₀
  let z₁ := applyC B C d₁
  let d₂ := scaled T z₁
  let z₂ := applyC B C d₂
  energy I t D + dot B d₀ z₀ + energy B T z₀ + dot B d₁ z₁ +
    energy B T z₁ + dot B d₂ z₂ + energy B T z₂ +
    η/(1-η)*energy B T z₂

def CoarseAbove (I B : Finset ℕ) (b : ℕ → ℕ) (t D : ℕ → ℝ)
    (C : ℕ → ℕ → ℝ) (z : ℕ → ℝ) :=
  ∀ j ∈ B, applyC B C (groupSum I b (scaled t D) + scaled (groupSum I b t) z) j ≤ z j

variable {S Q I B : Finset ℕ} {b : ℕ → ℕ} {g t D h z : ℕ → ℝ}
  {w r C : ℕ → ℕ → ℝ} {A η ε : ℝ}

theorem coarse_identity (hb : Groups I B b) (C : ℕ → ℕ → ℝ) (t D : ℕ → ℝ)
    (hη : η < 1) : six I t D (liftC b C) η = coarseSix I B b t D C η := by
  have he (x : ℝ) : x/(1-η) = x + η/(1-η)*x := by
    have := sub_pos.mpr hη
    field_simp
    ring
  unfold six
  dsimp only
  rw [group_step hb, group_step_lift hb, group_step_lift hb,
    group_lift_pairCost hb, group_lift_pairCost hb, group_pairCost hb, group_energy hb, he]
  unfold coarseSix pairCost step
  ring

theorem above_coarse (hb : Groups I B b) (hs : CoarseAbove I B b t D C z) :
    Above I t D (liftC b C) (z ∘ b) := by
  intro i hi
  rw [group_step hb, group_add_scaled]
  exact hs _ (hb i hi)

theorem residual_coarse (hb : Groups I B b)
    (hr : RowTest B (groupSum I b t) C h η) (hη : η < 1)
    (hε : 0 ≤ ε)
    (hs : ∀ j ∈ B, applyC B C (groupSum I b (scaled t D) + scaled (groupSum I b t) z) j -
      z j ≤ ε*h j) :
    Above I t D (liftC b C) (perturb z h (ε/(1-η)) ∘ b) := by
  have he : Residual I t D (liftC b C) (z ∘ b) (h ∘ b) ε := by
    intro i hi
    rw [group_step hb,group_add_scaled]
    exact hs _ (hb i hi)
  exact residual_above (group_row hb hr) hη hε he

theorem coarse_super_bound (hb : Groups I B b) (hc : MatrixOK B C)
    (ht : ∀ i ∈ I, 0 < t i) (hh : ∀ j ∈ B, 0 < h j)
    (hr : RowTest B (groupSum I b t) C h η) (hη : η < 1) (hd : Positive I D)
    (hz : Positive B z) (hs : Above I t D (liftC b C) (z ∘ b)) (x : ℕ → ℝ) :
    form I t D (liftC b C) x ≤ energy I t D + dot B (groupSum I b (scaled t D)) z := by
  rw [← group_dot hb]
  exact super_nonnegative (lift_matrix hb hc) ht (fun i hi => hh _ (hb i hi))
    (group_row hb hr) hη hd (fun i hi => hz _ (hb i hi)) hs x

theorem split_coarse_super (hs : Data S Q g) (hA : 0 ≤ A) (hw : Split Q I w)
    (hcap : Capacity Q I w r t) (he : SplitBounds S Q g A I w r D (liftC b C))
    (hb : Groups I B b) (hc : MatrixOK B C) (hh : ∀ j ∈ B, 0 < h j)
    (hr : RowTest B (groupSum I b t) C h η) (hη : η < 1)
    (hd : Positive I D) (hz : Positive B z) (ha : CoarseAbove I B b t D C z) :
    ∃ y, Feasible S Q A y ∧
      obj S g y ≤ A^2/G S g + (energy I t D + dot B (groupSum I b (scaled t D)) z) :=
  split_construct hs hA hw hcap he (coarse_super_bound hb hc hcap.tpos hh hr hη hd hz
    (above_coarse hb ha))

theorem split_coarse_six (hs : Data S Q g) (hA : 0 ≤ A) (hw : Split Q I w)
    (hcap : Capacity Q I w r t) (he : SplitBounds S Q g A I w r D (liftC b C))
    (hb : Groups I B b) (hc : MatrixOK B C) (hh : ∀ j ∈ B, 0 < h j)
    (hr : RowTest B (groupSum I b t) C h η) (hη : η < 1) :
    ∃ y, Feasible S Q A y ∧ obj S g y ≤ A^2/G S g + coarseSix I B b t D C η := by
  rw [← coarse_identity hb C t D hη]
  exact split_six hs hA hw hcap he (lift_matrix hb hc) (fun i hi => hh _ (hb i hi))
    (group_row hb hr) hη

end Ptwo.Gram
