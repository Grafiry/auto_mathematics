import Ptwo.Local
import Ptwo.RepeatSeries
import Ptwo.RepeatRange

/-! Explicit coefficients for the repeated-prime terms, with no external
analytic hypotheses. -/
noncomputable section
open Finset Real
open scoped BigOperators
namespace Ptwo.Repeat

def support (x Z : ℝ) := indices (radius x) (modulus Z)
def G (x Z : ℝ) := mass (radius x) (modulus Z)
def vector (x Z : ℝ) (p d : ℕ) : ℝ :=
  (Real.sqrt (Real.log p)/G x Z) * weight (radius x) d

variable {x Z : ℝ} {p d : ℕ}

lemma modulus_ok (hz : 23 ≤ Z) : Allowed (modulus Z) Z := by
  unfold modulus
  split
  · exact allowed31 ‹_›
  · exact allowed19 hz

lemma g_bound (x : ℝ) (hz : 23 ≤ Z) :
    0 < G x Z ∧ 2.2726 + 0.5/Z ≤ coeff x Z * G x Z := by
  have hZ : 0.5/Z ≤ (0.5:ℝ)/23 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) hz
  by_cases h : 37 ≤ Z
  · have hZ' : 0.5/Z ≤ (0.5:ℝ)/37 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) h
    simp only [G,modulus,coeff,radius,ite_eq_left h]
    split <;> constructor <;> linarith only [hZ',mass31.1,mass31.2]
  · simp only [G,modulus,coeff,radius,ite_eq_right h]
    split <;> constructor <;> linarith only [hZ,mass19.1,mass19.2]

lemma support_valid (hz : 23 ≤ Z) (hp : p ∈ marks x Z) (hd : d ∈ support x Z) :
    Squarefree d ∧ (d:ℝ) ≤ radius x ∧ ∀ q ∈ d.primeFactors, q < p := by
  obtain ⟨hI,hdiv⟩ := mem_filter.mp hd
  have hm := modulus_ok hz
  have hq := Nat.primeFactors_mono hdiv hm.sf.ne_zero
  refine ⟨hm.sf.squarefree_of_dvd hdiv, Nat.cast_le.mpr (mem_Icc.mp hI).2, ?_⟩
  intro q h
  exact_mod_cast (hm.small q (hq h)).trans_le (mem_marks.mp hp).2.1

lemma vector_base (x : ℝ) (hz : 23 ≤ Z) (p : ℕ) :
    base (support x Z) (vector x Z p) = Real.sqrt (Real.log p) := by
  unfold base vector
  rw [← mul_sum]
  exact div_mul_cancel₀ _ (g_bound x hz).1.ne'

lemma vector_local_norm (hz : 23 ≤ Z) (hp : p ∈ marks x Z) :
    localNorm (radius x) (rowConst (radius x)) (support x Z) (vector x Z p) ≤
    Real.log p / G x Z := by
  have hG := (g_bound x hz).1
  have hpr := (mem_marks.mp hp).1
  have hl : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hpr.one_le)
  let A := Real.sqrt (Real.log p) / G x Z
  calc
    _ ≤ ∑ d ∈ support x Z, A^2 * weight (radius x) d := by
      apply sum_le_sum
      intro d hd
      have hphi : 0 < (d.totient:ℝ) := by
        exact_mod_cast Nat.totient_pos.mpr (mem_Icc.mp (mem_filter.mp hd).1).1
      have hR := radius_pos x
      have hden : 0 < 1+0.64*((d:ℝ)/radius x)^3 := by positivity
      change d.totient * (A * weight (radius x) d)^2 * _ ≤ _
      calc
        _ ≤ d.totient * (A * weight (radius x) d)^2 *
            (1+0.64*((d:ℝ)/radius x)^3) := by
          gcongr
          exact row_le x
        _ = _ := by unfold weight; field_simp
    _ = A^2 * G x Z := (mul_sum _ _ _).symm
    _ = _ := by
      unfold A
      rw [div_pow,Real.sq_sqrt hl]
      field_simp

lemma cost_one (hx : 1 ≤ x) (hl : 21.75 ≤ L x) (hz : 23 ≤ Z) (hp : p ∈ marks x Z) :
    cost x (p^2) (support x Z) (vector x Z p) ≤ (Real.log p/(p:ℝ)^2)/G x Z := by
  obtain ⟨hpr,_,hu⟩ := mem_marks.mp hp
  have h : 1 ≤ (p^2:ℕ) := pow_pos hpr.pos _
  have hr : 1 ≤ (radius x:ℝ) := by exact_mod_cast radius_pos x
  refine (localBound x (p^2) (radius x) (support x Z) (vector x Z p)
    hx h hr (radius_ok hx hl hpr hu) ?_).trans ?_
  · intro d hd
    have hs := support_valid hz hp hd
    exact ⟨hs.1,hs.2.1⟩
  · rw [Nat.cast_pow,div_right_comm (Real.log p)]
    exact div_le_div_of_nonneg_right (vector_local_norm hz hp) (by positivity)

theorem total_bound (hx : 1 ≤ x) (hl : 21.75 ≤ L x) (hz : 23 ≤ Z) :
    (∑ p ∈ marks x Z, cost x (p^2) (support x Z) (vector x Z p)) ≤ coeff x Z/(Z-1) := by
  obtain ⟨hg,hc⟩ := g_bound x hz
  have ht := prime_tail (A:=marks x Z) hz
    (fun p hp ↦ ⟨(mem_marks.mp hp).1,(mem_marks.mp hp).2.1⟩) hc
  refine (sum_le_sum (s:=marks x Z) (fun p hp ↦ cost_one hx hl hz hp)).trans ?_
  rw [← sum_div]
  exact (div_le_div_of_nonneg_right ht hg.le).trans_eq (by field_simp)

theorem estimate (hx : 1 ≤ x) (hl : 21.75 ≤ L x) (hz : 23 ≤ Z) :
    ∃ (V : ℕ → Finset ℕ) (z : ℕ → ℕ → ℝ),
      (∀ p ∈ marks x Z, ∀ d ∈ V p, Squarefree d ∧ ∀ q ∈ d.primeFactors, q < p) ∧
      (∀ p ∈ marks x Z, base (V p) (z p) = Real.sqrt (Real.log p)) ∧
      (∑ p ∈ marks x Z, cost x (p^2) (V p) (z p)) ≤ coeff x Z/(Z-1) := by
  refine ⟨fun _ ↦ support x Z,vector x Z,?_,fun p _ ↦ vector_base x hz p,
    total_bound hx hl hz⟩
  intro p hp d hd
  have h := support_valid hz hp hd
  exact ⟨h.1,h.2.2⟩

end Ptwo.Repeat
