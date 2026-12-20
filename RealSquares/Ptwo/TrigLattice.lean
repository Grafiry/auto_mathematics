import Ptwo.TrigPoisson
import Ptwo.TrigZeta

/-! Exact lattice sums in the open interval, including nonintegral centres. -/
noncomputable section
open Filter Finset MeasureTheory Real
open scoped BigOperators Topology ComplexConjugate
namespace Ptwo.Trig

lemma H_pos {x : ℝ} (hx : 1 ≤ x) : 0 < H x := by unfold H; linarith

lemma endpoints (x : ℝ) : X x - H x = x^2 ∧ X x + H x = (x+1)^2 := by
  unfold H X H
  constructor <;> ring

lemma weight_mem {x : ℝ} (hx : 1 ≤ x) {t : ℝ}
    (hw : W ((t-X x)/H x) ≠ 0) : x^2 < t ∧ t < (x+1)^2 := by
  obtain ⟨h₁,h₂⟩ := W_support hw
  rw [lt_div_iff₀ (H_pos hx)] at h₁
  rw [div_lt_iff₀ (H_pos hx)] at h₂
  constructor <;> linarith [(endpoints x).1,(endpoints x).2]

lemma mem_band_of_nonzero {x : ℝ} (hx : 1 ≤ x) {m : ℕ} (hw : w x m ≠ 0) :
    m ∈ band x := by
  obtain ⟨h₁,h₂⟩ := weight_mem hx hw
  have hp : 0 < (m:ℝ) := lt_of_le_of_lt (sq_nonneg _) h₁
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by exact_mod_cast hp,Nat.le_floor h₂.le⟩,h₁,h₂⟩

private lemma sum_multiples (S : Finset ℕ) (g : ℤ → ℝ)
    (hneg : ∀ j : ℤ, j ≤ 0 → g j = 0) (hS : ∀ j : ℕ, j ∉ S → g j = 0)
    (d : ℕ) (hd : 0 < d) :
    (∑' k : ℤ, g ((d:ℤ) * k)) = ∑ j ∈ S with d ∣ j, g j := by
  let f : ℤ → ℝ := fun j ↦ if (d:ℤ) ∣ j then g j else 0
  have hi : Function.Injective (fun k : ℤ ↦ (d:ℤ) * k) :=
    fun _ _ h ↦ mul_left_cancel₀ (by exact_mod_cast hd.ne') h
  have hdi : Function.support f ⊆ Set.range (fun k : ℤ ↦ (d:ℤ) * k) := by
    intro j hj
    by_cases h : (d:ℤ) ∣ j
    · obtain ⟨k, hk⟩ := h
      exact ⟨k, hk.symm⟩
    · exact False.elim (hj (by simp [f, h]))
  have hni : Function.support f ⊆ Set.range (fun k : ℕ ↦ (k:ℤ)) := by
    intro j hj
    have h : 0 < j := by
      by_contra! hn
      exact hj (by simp [f, hneg j hn])
    exact ⟨j.toNat, Int.toNat_of_nonneg h.le⟩
  have hc : Function.Injective (fun k : ℕ ↦ (k:ℤ)) := Int.ofNat_injective
  calc
    _ = ∑' k : ℤ, f ((d:ℤ) * k) := by simp [f]
    _ = ∑' j : ℤ, f j := hi.tsum_eq hdi
    _ = ∑' j : ℕ, f (j:ℤ) := (hc.tsum_eq hni).symm
    _ = ∑ j ∈ S, f (j:ℤ) := tsum_eq_sum fun j hj ↦ by simp [f, hS j hj]
    _ = _ := by simp [f, Int.natCast_dvd_natCast, sum_filter]

/-- All terms with nonzero weight are in the finite open band. -/
lemma lattice_zero {x : ℝ} (hx : 1 ≤ x) {a : ℕ} (ha : 1 ≤ a) :
    (∑' n : ℤ, twist (X x) (H x) a 0 n) =
      ((∑ m ∈ band x with a ∣ m, w x m : ℝ):ℂ) := by
  let g : ℤ → ℝ := fun j ↦ W (((j:ℝ)-X x)/H x)
  have hneg : ∀ j : ℤ, j ≤ 0 → g j = 0 := by
    intro j hj
    by_contra h
    have h1 := (weight_mem hx h).1
    have h0 : (j:ℝ) ≤ 0 := by exact_mod_cast hj
    nlinarith
  have hS : ∀ j : ℕ, j ∉ band x → g j = 0 := by
    intro j hj
    by_contra h
    exact hj (mem_band_of_nonzero hx (by simpa [g, w] using h))
  have hg := sum_multiples (band x) g hneg hS a ha
  simp only [g, Int.cast_mul, Int.cast_natCast] at hg
  simp only [twist, mul_zero, wave_zero, mul_one, w, ← hg, Complex.ofReal_tsum]

lemma lattice_poisson {x : ℝ} (hx : 1 ≤ x) {a : ℕ} (ha : 1 ≤ a) :
    (((a:ℝ)/H x * ∑ m ∈ band x with a ∣ m, w x m : ℝ):ℂ) =
      ∑' n : ℤ, mode (X x) (H x) (n/a) := by
  have hH := H_pos hx
  have ha' : 0 < (a:ℝ) := by exact_mod_cast ha
  have hp := poisson (X x) (H x) a 0 hH ha'
  rw [lattice_zero hx ha] at hp
  simp only [zero_add] at hp
  rw [Complex.ofReal_mul, hp, ← mul_assoc, ← Complex.ofReal_mul,
    show ((a:ℝ)/H x)*(H x/a) = 1 by field_simp, Complex.ofReal_one, one_mul]

def pair (X H a : ℝ) (n : ℕ) : ℂ :=
  if n = 0 then 1 else mode X H (n/a) + conj (mode X H (n/a))

lemma pair_sum (X H a : ℝ) (hh : 0 < H) (ha : 0 < a) :
    Summable (pair X H a) ∧
      ∑' n : ℕ, pair X H a n = ∑' n : ℤ, mode X H (n/a) := by
  let f : ℤ → ℂ := fun n ↦ mode X H (n/a)
  have hs : Summable f := by simpa [f] using summable_mode X H a 0 hh ha
  have he : ∀ n : ℕ, f n + f (-n) = pair X H a n + if n = 0 then 1 else 0 := by
    intro n
    by_cases hn : n = 0
    · simp [hn, f, pair]
    · simp [hn, f, pair, neg_div, mode_neg]
  have hz : Summable (fun n : ℕ ↦ if n = 0 then (1:ℂ) else 0) := (hasSum_ite_eq 0 1).summable
  have hp : Summable (pair X H a) := by
    have h := hs.nat_add_neg.sub hz
    simpa only [he, add_sub_cancel_right] using h
  have h := tsum_nat_add_neg hs
  simp_rw [he] at h
  rw [hp.tsum_add hz, tsum_ite_eq] at h
  have hf : f 0 = 1 := by simp [f]
  rw [hf] at h
  exact ⟨hp, add_right_cancel h⟩

end Ptwo.Trig
