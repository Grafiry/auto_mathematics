import SqrtBound.MaskCount
import Mathlib.Algebra.Order.Chebyshev

/-!
# Exact differencing on an arbitrary finite subset of [K,4K]

We first prove the energy bound for unweighted amplitudes. The common
support is used only in the outer Cauchy inequality. It is removed
before evaluating any of the off-diagonal terms.
-/

noncomputable section
open Finset
open scoped ComplexConjugate
namespace RootSieve.Mask

variable {H K Q r s : ℕ} {I : Finset ℕ} {f : ℕ → ℂ}

def restrictTo (I : Finset ℕ) (f : ℕ → ℂ) (k : ℕ) : ℂ :=
  if k ∈ I then f k else 0

def twist (u : ℂ) (f : ℕ → ℂ) (k : ℕ) : ℂ := u^k * f k

def row (I J : Finset ℕ) (f : ℕ → ℂ) (k : ℕ) : ℂ :=
  ∑ j ∈ J, restrictTo I f (k+j)

open Classical in
def corrSum (H Q r s : ℕ) (I : Finset ℕ) (f : ℕ → ℂ) : ℝ :=
  ∑ q ∈ Icc 1 Q with eligible H r s q, ‖corr I f q‖

theorem corrSum_nonneg : 0 ≤ corrSum H Q r s I f :=
  sum_nonneg fun _ _ => norm_nonneg _

theorem sum_translate (hI : I ⊆ Icc K (4*K)) {j : ℕ} (hj : j ≤ K) (g : ℕ → ℂ) :
    ∑ k ∈ range (4*K+1), restrictTo I g (k+j) = ∑ k ∈ I, g k := by
  simp only [restrictTo, ← sum_filter]
  refine sum_bij (fun k _ => k+j) (fun k hk => (mem_filter.mp hk).2)
    (fun _ _ _ _ h => Nat.add_right_cancel h) ?_ (fun _ _ => rfl)
  intro n hn
  obtain ⟨hn₀, hn₁⟩ := mem_Icc.mp (hI hn)
  have e : n-j+j = n := Nat.sub_add_cancel (hj.trans hn₀)
  exact ⟨n-j, mem_filter.mpr ⟨mem_range.mpr (by omega), e.symm ▸ hn⟩, e⟩

theorem twist_unit (hf : UnitCoeffs f) {u : ℂ} (hu : ‖u‖ = 1) :
    UnitCoeffs (twist u f) := by
  intro k
  simpa [twist, norm_mul, norm_pow, hu] using hf k

theorem corr_twist {u : ℂ} (hu : ‖u‖ = 1) (I : Finset ℕ) (f : ℕ → ℂ) (q : ℕ) :
    corr I (twist u f) q = u^q * corr I f q := by
  unfold corr
  rw [Finset.mul_sum]
  refine sum_congr rfl fun k _ => ?_
  have e : u^k * conj (u^k) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_pow, hu]
    simp
  simp only [twist, map_mul, pow_add]
  calc
    _ = (u^k * conj (u^k)) * (u^q * (f (k+q) * conj (f k))) := by ring
    _ = _ := by rw [e, one_mul]

theorem corr_eval (hI : I ⊆ Icc K (4*K)) (f : ℕ → ℂ) {j l : ℕ}
    (hj : j ≤ K) (hjl : j ≤ l) :
    ∑ k ∈ range (4*K+1), restrictTo I f (k+l) * conj (restrictTo I f (k+j)) =
      corr I f (l-j) := by
  let g (k : ℕ) := restrictTo I f (k + (l-j)) * conj (f k)
  calc
    _ = ∑ k ∈ range (4*K+1), restrictTo I g (k+j) := by
      refine sum_congr rfl fun k _ => ?_
      by_cases hk : k+j ∈ I <;> simp [g, restrictTo, hk, Nat.add_assoc, Nat.add_sub_of_le hjl]
    _ = _ := by
      rw [sum_translate hI hj, corr, sum_filter]
      refine sum_congr rfl fun k _ => ?_
      simp [g, restrictTo, ite_mul]

private theorem energy_triangle (A J : Finset ℕ) (g : ℕ → ℕ → ℂ) :
    ∑ k ∈ A, ‖∑ j ∈ J, g k j‖^2 ≤
      ∑ j ∈ J, ∑ l ∈ J, ‖∑ k ∈ A, g k j * conj (g k l)‖ := by
  have h : 0 ≤ ∑ k ∈ A, ‖∑ j ∈ J, g k j‖^2 := sum_nonneg fun _ _ => sq_nonneg _
  calc
    _ = ‖∑ k ∈ A, (∑ j ∈ J, g k j) * conj (∑ j ∈ J, g k j)‖ := by
      simp only [Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_sum,
        Complex.norm_real, Real.norm_of_nonneg h]
    _ = ‖∑ j ∈ J, ∑ l ∈ J, ∑ k ∈ A, g k j * conj (g k l)‖ := by
      simp only [map_sum, sum_mul_sum]
      rw [sum_comm]
      exact congrArg norm (sum_congr rfl fun j _ => sum_comm)
    _ ≤ _ := norm_sum_le_of_le _ fun _ _ => norm_sum_le _ _

private def side (I : Finset ℕ) (f : ℕ → ℂ) (j l : ℕ) : ℝ :=
  if j < l then ‖corr I f (l-j)‖ else 0

private theorem pair_bound (hI : I ⊆ Icc K (4*K)) (hf : UnitCoeffs f) {u : ℂ} (hu : ‖u‖ = 1)
    {j l : ℕ} (hj : j ≤ K) (hl : l ≤ K) :
    ‖∑ k ∈ range (4*K+1), restrictTo I (twist u f) (k+j) *
        conj (restrictTo I (twist u f) (k+l))‖ ≤
      (if j = l then (4*(K:ℝ)+1) else 0) + side I f j l + side I f l j := by
  rcases lt_trichotomy j l with h|h|h
  · rw [← Complex.norm_conj, map_sum]
    simp only [map_mul, starRingEnd_self_apply, mul_comm (conj _)]
    rw [corr_eval hI _ hj h.le, corr_twist hu, norm_mul, norm_pow, hu]
    simp [side, h, h.ne, h.not_gt]
  · subst l
    simp only [side, ite_true, lt_self_iff_false, ite_false, add_zero]
    calc
      _ ≤ ∑ _ ∈ range (4*K+1), (1:ℝ) := by
        refine norm_sum_le_of_le _ fun k _ => ?_
        rw [norm_mul, Complex.norm_conj]
        have hnorm : ‖restrictTo I (twist u f) (k+j)‖ ≤ 1 := by
          by_cases hk : k+j ∈ I
          · simpa [restrictTo, hk] using twist_unit hf hu (k+j)
          · simp [restrictTo, hk]
        simpa using mul_le_mul hnorm hnorm (norm_nonneg _) zero_le_one
      _ = _ := by simp
  · rw [corr_eval hI _ hl h.le, corr_twist hu, norm_mul, norm_pow, hu]
    simp [side, h, h.ne', h.not_gt]

private theorem side_bound (D : ShiftData H K Q r s) {j : ℕ} (hj : j ∈ D.shifts) :
    ∑ l ∈ D.shifts, side I f j l ≤ corrSum H Q r s I f := by
  classical
  let A := D.shifts.filter (j < ·)
  let g (l : ℕ) := l-j
  have inj : Set.InjOn g ↑A := by
    intro x hx y hy h
    have hx' := (mem_filter.mp hx).2
    have hy' := (mem_filter.mp hy).2
    unfold g at h
    omega
  have sub : A.image g ⊆ (Icc 1 Q).filter (eligible H r s) := by
    intro q hq
    obtain ⟨l, hl, rfl⟩ := mem_image.mp hq
    obtain ⟨hl', hjl⟩ := mem_filter.mp hl
    have hlQ := D.small l hl'
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.sub_pos_of_lt hjl, (Nat.sub_le l j).trans hlQ⟩,
      D.gap j hj l hl' hjl.le⟩
  calc
    _ = ∑ q ∈ A.image g, ‖corr I f q‖ := by
      rw [sum_image inj]
      simp [A, g, side, sum_filter]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => norm_nonneg _

theorem twisted_energy (D : ShiftData H K Q r s) (hQ : Q ≤ K) (hI : I ⊆ Icc K (4*K))
    (hf : UnitCoeffs f) {u : ℂ} (hu : ‖u‖ = 1) :
    ∑ k ∈ range (4*K+1), ‖row I D.shifts (twist u f) k‖^2 ≤
      D.shifts.card * (4*(K:ℝ)+1 + 2*corrSum H Q r s I f) := by
  have hside : ∑ j ∈ D.shifts, ∑ l ∈ D.shifts, side I f j l ≤
      D.shifts.card * corrSum H Q r s I f := by
    simpa using sum_le_sum (s := D.shifts) fun j hj => side_bound (I:=I) (f:=f) D hj
  have hside' : ∑ j ∈ D.shifts, ∑ l ∈ D.shifts, side I f l j ≤
      D.shifts.card * corrSum H Q r s I f := by rw [sum_comm]; exact hside
  have hdiag : ∑ j ∈ D.shifts, ∑ l ∈ D.shifts, (if j = l then (4*(K:ℝ)+1) else 0) =
      D.shifts.card * (4*(K:ℝ)+1) := by
    calc
      _ = ∑ _ ∈ D.shifts, (4*(K:ℝ)+1) :=
        sum_congr rfl fun j hj => by simp [hj]
      _ = _ := by simp [mul_add]
  refine (energy_triangle _ _ (fun k j => restrictTo I (twist u f) (k+j))).trans ?_
  refine (sum_le_sum (s:=D.shifts) (fun j hj => sum_le_sum (s:=D.shifts)
    (fun l hl => pair_bound hI hf hu ((D.small j hj).trans hQ) ((D.small l hl).trans hQ)))).trans ?_
  simp only [sum_add_distrib, hdiag]
  exact (add_le_add (add_le_add le_rfl hside) hside').trans_eq (by ring)

theorem twisted_block (D : ShiftData H K Q r s) (hQ : Q ≤ K) (hI : I ⊆ Icc K (4*K))
    (hf : UnitCoeffs f) {u : ℂ} (hu : ‖u‖ = 1) :
    ‖∑ k ∈ D.cut, row I D.shifts (twist u f) k‖^2 ≤
      D.cut.card * (D.shifts.card * (4*(K:ℝ)+1 + 2*corrSum H Q r s I f)) := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  refine sq_sum_le_card_mul_sum_sq.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  exact (sum_le_sum_of_subset_of_nonneg D.inside (fun _ _ _ => sq_nonneg _)).trans
    (twisted_energy D hQ hI hf hu)

end RootSieve.Mask
