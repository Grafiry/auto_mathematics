import Ptwo.HighEnclosure

/-! Verifying the chosen shifts for both types of high-prime offer. -/
noncomputable section
open Real Finset
namespace Ptwo.High
open Fixed FullPrice

variable {s : Scene} {x Z : ℝ} {b : Band} {u : Bool} {o : Offer}

def shift (o : Offer) (bulk : Bool) : ℝ := if bulk then 0.963 else cubicCV o.r
def upper (bulk : Bool) : ℝ := if bulk then 1.25 else 1.26
def baseCode (s : Scene) (b : Band) (bulk : Bool) :=
  if bulk then 9630000000 else selectCV s b

lemma shift_pos (o : Offer) (u : Bool) : 0 < shift o u := by
  unfold shift cubicCV
  split_ifs <;> norm_num

lemma Encloses.rc (he : Encloses x b u o) : 0 ≤ o.r ∧ 0 ≤ o.c := by
  have h := he.shape
  unfold kind at h
  split at h
  · exact ⟨by linarith [h.1],by rw [h.2.2]; norm_num⟩
  · exact ⟨by linarith [h.1],by rw [h.2.2]; exact row_nonneg _⟩

lemma Encloses.regime (he : Encloses x b u o) :
    Regime o.r o.k o.c (shift o u) (upper u) := by
  have h := he.shape
  refine ⟨shift_pos o u,by unfold upper;split <;> norm_num,?_⟩
  cases u
  · exact Or.inl ⟨h.1,h.2.1,h.2.2,le_rfl,le_rfl⟩
  · exact Or.inr ⟨h.1,h.2.1,h.2.2,le_rfl,le_rfl⟩

lemma shift_upper (o : Offer) (u : Bool) : shift o u ≤ value (cvHi u) := by
  cases u
  · change cubicCV _ ≤ value 11850000000
    unfold cubicCV
    split_ifs <;> norm_num [value,S]
  · norm_num [shift,cvHi,value,S]

lemma upper_code (u : Bool) : upper u = value (upperC u) := by
  cases u <;> norm_num [upper,upperC,value,S]

lemma shift_le_upper (o : Offer) (u : Bool) : shift o u ≤ upper u :=
  (shift_upper o u).trans (by cases u <;> norm_num [cvHi,value,S,upper])

private lemma test_radius (h : Applies s x Z) (he : Encloses x b u o)
    (n : ℕ) (hn : n*s.h1 ≤ 1000*(b.yl+b.gl)) : (n:ℝ)/2000 ≤ o.r := by
  have hl := h.lpos
  have h₁ := (le_div_iff₀ hl).mp he.yl
  have h₂ := (le_div_iff₀ hl).mp he.gl
  have h₃ := (div_le_iff₀ hl).mp h.h_upper
  have hv := mono hn
  rw [value_natmul,value_natmul,value_add,Nat.cast_ofNat] at hv
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_right hv hl.le,
    mul_le_mul_of_nonneg_left h₃ (Nat.cast_nonneg (α:=ℝ) n)]

private lemma step_mono (r : ℝ) {C D : ℝ} {f : ℝ → ℝ}
    (hf : Monotone f ∧ ∀ x, f x ≤ C) (h : C ≤ D) :
    Monotone (fun x ↦ if r ≤ x then D else f x) ∧
    ∀ x, (if r ≤ x then D else f x) ≤ D := by
  have hh : ∀ x, (if r ≤ x then D else f x) ≤ D :=
    fun x ↦ by split <;> [exact le_rfl;exact (hf.2 x).trans h]
  refine ⟨?_,hh⟩
  intro x y hxy
  by_cases hy : r ≤ y
  · simp only [ite_eq_left hy]
    exact hh x
  · simp only [ite_eq_right hy,ite_eq_right (show ¬r ≤ x from fun hx ↦ hy (hx.trans hxy))]
    exact hf.1 hxy

private lemma cubic_mono : Monotone cubicCV := by
  have h0 : Monotone (fun _ : ℝ ↦ (0.14:ℝ)) ∧ ∀ _ : ℝ, (0.14:ℝ) ≤ 0.14 :=
    ⟨monotone_const,fun _ ↦ le_rfl⟩
  have h1 := step_mono 0.694 (D:=0.52) h0 (by norm_num)
  have h2 := step_mono 1.1 (D:=0.6) h1 (by norm_num)
  have h3 := step_mono 1.5 (D:=0.65) h2 (by norm_num)
  have h4 := step_mono 2 (D:=0.8) h3 (by norm_num)
  have h5 := step_mono 3 (D:=0.98) h4 (by norm_num)
  have h6 := step_mono 3.5 (D:=1.09) h5 (by norm_num)
  have h7 := step_mono 5 (D:=1.14) h6 (by norm_num)
  have h8 := step_mono 10 (D:=1.15) h7 (by norm_num)
  have h9 := step_mono 16 (D:=1.185) h8 (by norm_num)
  exact h9.1

set_option maxHeartbeats 800000 in
lemma baseCode_le (h : Applies s x Z) (he : Encloses x b u o) :
    value (baseCode s b u) ≤ shift o u := by
  cases u
  · change value (selectCV s b) ≤ cubicCV o.r
    unfold selectCV
    dsimp only
    split
    · rename_i hn
      refine le_trans ?_ (cubic_mono (test_radius h he 32000 hn))
      norm_num [cubicCV,value,S]
    split
    · rename_i hn
      refine le_trans ?_ (cubic_mono (test_radius h he 20000 hn))
      norm_num [cubicCV,value,S]
    split
    · rename_i hn
      refine le_trans ?_ (cubic_mono (test_radius h he 10000 hn))
      norm_num [cubicCV,value,S]
    split
    · rename_i hn
      refine le_trans ?_ (cubic_mono (test_radius h he 7000 hn))
      norm_num [cubicCV,value,S]
    split
    · rename_i hn
      refine le_trans ?_ (cubic_mono (test_radius h he 6000 hn))
      norm_num [cubicCV,value,S]
    split
    · rename_i hn
      refine le_trans ?_ (cubic_mono (test_radius h he 4000 hn))
      norm_num [cubicCV,value,S]
    split
    · rename_i hn
      refine le_trans ?_ (cubic_mono (test_radius h he 3000 hn))
      norm_num [cubicCV,value,S]
    split
    · rename_i hn
      refine le_trans ?_ (cubic_mono (test_radius h he 2200 hn))
      norm_num [cubicCV,value,S]
    split
    · rename_i hn
      refine le_trans ?_ (cubic_mono (test_radius h he 1388 hn))
      norm_num [cubicCV,value,S]
    unfold cubicCV
    split_ifs <;> norm_num [value,S]
  · norm_num [baseCode,shift,value,S]

lemma active_radius (h : Applies s x Z) (hr : Z ≤ Real.exp o.r) : 3.5 ≤ o.r := by
  have h₀ : Real.exp (3.5:ℝ) ≤ 37 := by
    apply (sq_le_sq₀ (Real.exp_pos _).le (by norm_num)).mp
    rw [← Real.exp_nat_mul,show ((2:ℕ):ℝ)*3.5 = ((7:ℕ):ℝ)*1 by norm_num,Real.exp_nat_mul]
    exact (pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_d9.le 7).trans (by norm_num)
  exact Real.exp_le_exp.mp (h₀.trans (h.z37.trans hr))

lemma active_lower (h : Applies s x Z) (he : Encloses x b u o)
    (hr : Z ≤ Real.exp o.r) : value (cvLo s b u) ≤ shift o u := by
  cases u
  · change value (max 10900000000 (selectCV s b)) ≤ cubicCV o.r
    rw [value_max]
    refine max_le ?_ (baseCode_le h he)
    refine le_trans ?_ (cubic_mono (active_radius h hr))
    norm_num [value,S,cubicCV]
  · norm_num [cvLo,shift,value,S]

lemma code_pos (s : Scene) (b : Band) (u : Bool) : 0.9 ≤ value (cvLo s b u) := by
  cases u
  · exact le_trans (by norm_num [value,S] : (0.9:ℝ) ≤ value 10900000000)
      (mono (le_max_left _ _))
  · norm_num [cvLo,value,S]

end Ptwo.High
