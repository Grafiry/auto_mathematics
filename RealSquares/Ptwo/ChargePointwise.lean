import Ptwo.ChargeSingle

/-!
# The ordered-prime pointwise majorant

In the last case the second factor exceeds the support radius of every
square. Its repetition is excluded by the large-square correction.
The third square can therefore again involve at most one earlier prime.
-/

noncomputable section
open Finset
namespace Ptwo.Charge

variable {m a b c : ℕ} {P : Plan} {ell Z x : ℝ}

private theorem sum_two {I : Finset ℕ} {g : ℕ → ℝ} (hg : ∀ p, 0 ≤ g p)
    (ha : a ∈ I) (hb : b ∈ I) (hab : a < b) :
    g a + g b ≤ ∑ p ∈ I, g p := by
  rw [← sum_erase_add I _ hb]
  exact add_le_add (single_le_sum (fun p _ => hg p) (mem_erase.mpr ⟨hab.ne, ha⟩)) le_rfl

private theorem sum_three {I : Finset ℕ} {g : ℕ → ℝ} (hg : ∀ p, 0 ≤ g p)
    (ha : a ∈ I) (hb : b ∈ I) (hc : c ∈ I) (hab : a < b) (hbc : b < c) :
    g a + g b + g c ≤ ∑ p ∈ I, g p := by
  rw [← sum_erase_add I _ hc]
  exact add_le_add (sum_two hg (mem_erase.mpr ⟨(hab.trans hbc).ne,ha⟩)
    (mem_erase.mpr ⟨hbc.ne,hb⟩) hab) le_rfl

private theorem second_mark (hv : Valid ell Z P) (f : First m a b c)
    (hb : (b:ℝ) < Real.exp ell) (hnb : ¬ P.small b) (hna : ¬ P.small a) :
    min (ell - Real.log b) (Real.log a) ≤ mark P m b := by
  apply later_mark hv f.pb f.dvd₂ hb hnb f.pa hna
  intro d hd r hr hrm
  exact f.second r (Nat.mem_primeFactors.mp hr).1 hrm ((hv.support b f.pb hb d hd).2.2 r hr)

private theorem third_mark (hv : Valid ell Z P) (f : First m a b c)
    (hc : (c:ℝ) < Real.exp ell) (hnc : ¬ P.small c) (hna : ¬ P.small a)
    (hradius : Real.exp (ell/2) < b) :
    min (ell - Real.log c) (Real.log a) ≤ mark P m c := by
  apply later_mark hv f.pc f.dvd₃ hc hnc f.pa hna
  intro d hd r hr hrm
  have hr' := Nat.mem_primeFactors.mp hr
  have hrd := Nat.le_of_dvd (Nat.pos_of_ne_zero hr'.2.2) hr'.2.1
  have hdb := (hv.support c f.pc hc d hd).2.1.trans hradius
  exact f.second r hr'.1 hrm (hrd.trans_lt (Nat.cast_lt.mp hdb))

private theorem distinct_marks (hv : Valid ell Z P) (f : First m a b c)
    (ha : (a:ℝ) < Real.exp ell) (hb : (b:ℝ) < Real.exp ell) (hab : a < b)
    (hna : ¬ P.small a) (hno : ¬largeSquare Z m)
    (hsum : Real.log a + Real.log b + Real.log c < 2*ell) :
    ell ≤ ∑ p ∈ P.marks, mark P m p := by
  have hnb : ¬ P.small b := fun h => hna (hv.initial a b f.pa f.pb hab h)
  have h₁ : ell - Real.log a ≤ mark P m a := by
    rw [first_mark hv f ha]
    exact hv.head a f.pa ha hna
  have h₂ := second_mark hv f hb hnb hna
  have ma := hv.cover a f.pa ha
  have mb := hv.cover b f.pb hb
  by_cases hs : Real.log a + Real.log b ≤ ell
  · rw [min_eq_right (by linarith only [hs])] at h₂
    exact (by linarith only [h₁,h₂] : ell ≤ mark P m a + mark P m b).trans
      (sum_two (mark_nonneg P m) ma mb hab)
  have hab' := log_mono f.pa f.ab
  have hbc' := log_mono f.pb f.bc
  have hradius : Real.exp (ell/2) < b :=
    (Real.lt_log_iff_exp_lt (by exact_mod_cast f.pb.pos : 0 < (b:ℝ))).mp
      (by linarith only [hs,hab'])
  have hbc : b < c := f.bc.lt_of_ne fun e =>
    hno ⟨b,f.pb,hv.zhi.trans hradius.le,f.sq₂ e⟩
  have hc := lt_exp f.pc (by linarith only [hs,hsum] : Real.log c < ell)
  have hnc : ¬ P.small c := fun h => hna (hv.initial a c f.pa f.pc (hab.trans hbc) h)
  have h₃ := third_mark hv f hc hnc hna hradius
  rw [min_eq_left (by linarith only [hs])] at h₂
  rw [min_eq_left (by linarith only [hs,hbc'])] at h₃
  refine le_trans ?_ (sum_three (mark_nonneg P m) ma mb (hv.cover c f.pc hc) hab hbc)
  linarith only [h₁,h₂,h₃,hsum]

theorem pointwise_of_upper (hv : Valid ell Z P) (hm : 1 ≤ m)
    (hu : (m:ℝ) < Real.exp (2*ell)) (hΩ : 3 ≤ Omega m) :
    ell ≤ charge ell Z P m := by
  classical
  have hn := sum_nonneg (s:=P.marks) (fun p _ => mark_nonneg P m p)
  have hr := sum_nonneg (s:=P.repeats) (fun p _ => repeat_nonneg P m p)
  unfold charge
  by_cases hno : largeSquare Z m
  · rw [ite_eq_left hno]
    exact le_add_of_nonneg_left (add_nonneg hn hr)
  rw [ite_eq_right hno, add_zero]
  obtain ⟨a,b,c,f⟩ := first_exists hm hΩ
  have hsum := f.log_sum hm hu
  have hab := log_mono f.pa f.ab
  have hbc := log_mono f.pb f.bc
  have h0 := log_nonneg f.pa
  have hb := lt_exp f.pb (by linarith only [hsum,hbc,h0] : Real.log b < ell)
  have ha := (Nat.cast_le.mpr f.ab).trans_lt hb
  have h₁ : (base (P.S a) (P.y a))^2 ≤ ∑ p ∈ P.marks, mark P m p := by
    rw [← first_mark hv f ha]
    exact single_le_sum (fun p _ => mark_nonneg P m p) (hv.cover a f.pa ha)
  by_cases hna : P.small a
  · exact ((hv.small_head a f.pa ha hna).trans h₁).trans (le_add_of_nonneg_right hr)
  rcases f.ab.eq_or_lt with he|hlt
  · have haz : (a:ℝ) < Z := lt_of_not_ge fun h => hno ⟨a,f.pa,h,f.sq₁ he⟩
    have h₂ : Real.log a ≤ ∑ p ∈ P.repeats, repeatMark P m p :=
      (first_repeat hv f haz hna he).trans (single_le_sum (fun p _ => repeat_nonneg P m p)
        (hv.square_cover a f.pa haz hna))
    linarith only [h₁,h₂,hv.head a f.pa ha hna]
  · exact (distinct_marks hv f ha hb hlt hna hno hsum).trans (le_add_of_nonneg_right hr)

theorem pointwise (hx : 1 ≤ x) (hL : L x ≤ ell) (hv : Valid ell Z P)
    (hm : m ∈ band x) (hΩ : 3 ≤ Omega m) :
    ell ≤ charge ell Z P m :=
  pointwise_of_upper hv (mem_Icc.mp (mem_filter.mp hm).1).1 (band_upper hx hL hm) hΩ

end Ptwo.Charge
