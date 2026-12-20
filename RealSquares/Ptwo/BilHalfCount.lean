import Ptwo.BilHalfFirst

/-! Weighted fibres. For fixed denominator k and retained factor r, each
summand is charged against the *largest* remaining common factor in the
same slice. This proves the half-power improvement with no loss. -/
noncomputable section
open Finset
open scoped BigOperators
namespace Ptwo.Bil
open Local

def tilt (R : ℝ) (i : Trip) :=
  Real.sqrt (i.1.1 / R) * Real.sqrt (i.1.2 / R)

def halfWt (R : ℝ) (i : Trip) := wt i / tilt R i

variable {S : Finset ℕ} {R : ℝ} {k r v : ℕ} {i j : Trip}

lemma tilt_pos (hR : 0 < R) (hS : Support S R) (hi : i ∈ triples S) :
    0 < tilt R i := by
  have h1 := hS.pos (mem_triples.mp hi).1.1
  have h2 := hS.pos (mem_triples.mp hi).1.2
  unfold tilt
  positivity

lemma tilt_sq (hR : 0 < R) (hi : i ∈ fiber S k) :
    tilt R i ^ 2 = ((k:ℝ)*i.2*(commonRest i:ℝ)^2) / R^2 := by
  obtain ⟨hi,hk⟩ := mem_filter.mp hi
  rw [tilt,mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity),
    ← hk,← Nat.cast_pow,← Nat.cast_mul,← Nat.cast_mul,product_key hi,Nat.cast_mul]
  ring

lemma slice_cross (hR : 0 < R) (hS : Support S R) (hi : i ∈ fiber S k)
    (hj : j ∈ fiber S k) (hr : i.2 = j.2) :
    halfWt R i * commonRest j * k ≤ R^2 := by
  have hi' := (mem_filter.mp hi).1
  have hpos := tilt_pos hR hS hi'
  have hwt := wt_nonneg i
  have hmul := product_limit hS hj
  rw [← hr] at hmul
  rw [halfWt,div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ hpos]
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  calc
    _ ≤ ((i.2 * (commonRest i:ℝ)) * commonRest j * k)^2 := by
      gcongr
      exact mult_common hS hi'
    _ = ((k:ℝ)*i.2*(commonRest i:ℝ)^2) * ((k:ℝ)*i.2*(commonRest j:ℝ)^2) := by ring
    _ ≤ ((k:ℝ)*i.2*(commonRest i:ℝ)^2) * R^2 := mul_le_mul_of_nonneg_left hmul (by positivity)
    _ = _ := by rw [mul_pow (R^2),tilt_sq hR hi]; field_simp

private lemma slice_half_bound (hR : 0 < R) (hS : Support S R) (hk : 0 < k) (A : Finset Trip)
    (hA : ∀ i ∈ A, i ∈ fiber S k ∧ i.2 = r ∧ exclusive i = v) :
    ∑ i ∈ A, halfWt R i ≤ R^2 / k := by
  by_cases hs : A.Nonempty
  · obtain ⟨m,hm,hmax⟩ := A.exists_max_image commonRest hs
    have hm' := (hA m hm).1
    have hsub : ∀ i ∈ A, i ∈ triples S := fun i hi ↦ (mem_filter.mp (hA i hi).1).1
    have hcard : A.card ≤ commonRest m := by
      have h : A.card ≤ (Icc 1 (commonRest m)).card := by
        apply card_le_card_of_injOn commonRest
        · intro i hi
          exact mem_Icc.mpr ⟨commonRest_pos (hsub i hi),hmax i hi⟩
        · intro i hi j hj he
          obtain ⟨hi',hi₁,hi₂⟩ := hA i hi
          obtain ⟨hj',hj₁,hj₂⟩ := hA j hj
          exact identify hS (hsub i hi) (hsub j hj)
            ((mem_filter.mp hi').2.trans (mem_filter.mp hj').2.symm)
            (hi₁.trans hj₁.symm) (hi₂.trans hj₂.symm) he
      simpa using h
    have hmax' : 0 < (commonRest m:ℝ) := by exact_mod_cast commonRest_pos (hsub m hm)
    have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
    calc
      _ ≤ ∑ _i ∈ A, (R^2/k)/commonRest m := by
        apply sum_le_sum
        intro i hi
        rw [le_div_iff₀ hmax',le_div_iff₀ hk']
        exact slice_cross hR hS (hA _ hi).1 hm'
          ((hA i hi).2.1.trans (hA m hm).2.1.symm)
      _ ≤ (commonRest m:ℝ) * ((R^2/k)/commonRest m) := by
        rw [sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (by positivity)
      _ = _ := by rw [mul_div_cancel₀ _ hmax'.ne']
  · rw [not_nonempty_iff_eq_empty.mp hs,sum_empty]
    positivity

theorem fiber_mass_half (hR : 0 < R) (hS : Support S R) (hk : k ∈ keys S) :
    (∑ i ∈ fiber S k, halfWt R i) ≤ (3:ℝ)^k.primeFactors.card * (R^2/k) := by
  have hK := (hS.keys k hk).1
  have hk0 := Nat.pos_of_ne_zero hK.ne_zero
  have hmap : ∀ i ∈ fiber S k, i.2 ∈ k.divisors := by
    intro i hi
    rw [Nat.mem_divisors,← (mem_filter.mp hi).2]
    exact ⟨dvd_mul_left _ _,(by rw [(mem_filter.mp hi).2]; exact hK.ne_zero)⟩
  rw [← sum_fiberwise_of_maps_to (g := fun i : Trip ↦ i.2) hmap (halfWt R),
    ← assignments hK,sum_mul]
  apply sum_le_sum
  intro r hr
  have hr0 := Nat.pos_of_mem_divisors hr
  let A := (fiber S k).filter (fun i ↦ i.2 = r)
  have hv : ∀ i ∈ A, exclusive i ∈ (k/r).divisors := by
    intro i hi
    obtain ⟨hi',he⟩ := mem_filter.mp hi
    have hkr : 0 < k/r := Nat.div_pos (Nat.divisor_le hr) hr0
    refine Nat.mem_divisors.mpr ⟨?_,hkr.ne'⟩
    rw [← (mem_filter.mp hi').2,key,den,he,Nat.mul_div_cancel _ hr0]
    exact dvd_mul_right _ _
  rw [← sum_fiberwise_of_maps_to hv (halfWt R)]
  have heq : ((k/r).divisors.card:ℝ) * (R^2/k) =
      ∑ _v ∈ (k/r).divisors, R^2/k := by rw [sum_const,nsmul_eq_mul]
  rw [heq]
  apply sum_le_sum
  intro v _
  apply slice_half_bound (r:=r) (v:=v) hR hS hk0
  intro i hi
  obtain ⟨hi',he⟩ := mem_filter.mp hi
  exact ⟨(mem_filter.mp hi').1, (mem_filter.mp hi').2, he⟩

end Ptwo.Bil
