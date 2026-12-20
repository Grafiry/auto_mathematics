import SqrtBound.VDGeometry

/-! The half weights at the two ends, the reversal of the signed frequency,
and the comparison between the two exact finite supports. -/
noncomputable section
open Finset
open scoped BigOperators
namespace RootSieve.VD
variable {M F Y a b t : ℝ} {ψ : ℝ → ℝ}

private lemma weight_inside (ha : a < t) (hb : t < b) : starWeight a b t = 1 := by
  simp [starWeight, ha.ne', hb.ne]

lemma star_reflect (a b : ℝ) (u : ℝ → ℂ) :
    starSum a b u = starSum (-b) (-a) (fun t ↦ u (-t)) := by
  unfold starSum
  refine sum_bij' (fun z _ ↦ -z) (fun z _ ↦ -z) ?_ ?_ ?_ ?_ ?_
  · intro z hz
    simp only [mem_Icc, Int.ceil_le, Int.le_floor] at hz ⊢
    rw [Int.cast_neg]
    exact ⟨neg_le_neg hz.2, neg_le_neg hz.1⟩
  · intro z hz
    simp only [mem_Icc, Int.ceil_le, Int.le_floor] at hz ⊢
    rw [Int.cast_neg]
    constructor <;> linarith [hz.1,hz.2]
  · intro z _
    exact neg_neg _
  · intro z _
    exact neg_neg _
  · intro z _
    simp [starWeight, or_comm]

/-- Zero summands allow the two index sets to have different endpoints. -/
lemma star_positive (ha : 0 < a) (u : ℝ → ℂ) (A : Finset ℕ)
    (hA : ∀ n ∈ A, 0 < n)
    (hIn : ∀ x : ℝ, 0 < x → u x ≠ 0 → a < x ∧ x < b)
    (hOut : ∀ n : ℕ, 0 < n → u n ≠ 0 → n ∈ A) :
    starSum a b u = ∑ n ∈ A, u n := by
  symm
  unfold starSum
  refine sum_bij_ne_zero (fun (n:ℕ) _ _ ↦ (n:ℤ)) ?_ ?_ ?_ ?_
  · intro n hn hu
    have hi := hIn n (by exact_mod_cast hA n hn) hu
    rw [mem_Icc, Int.ceil_le, Int.le_floor, Int.cast_natCast]
    exact ⟨hi.1.le, hi.2.le⟩
  · intro i _ _ j _ _ he
    exact Int.ofNat_injective he
  · intro z hz hu
    have hzr : 0 < (z:ℝ) := ha.trans_le (Int.ceil_le.mp (mem_Icc.mp hz).1)
    have hzp : 0 < z := by exact_mod_cast hzr
    have he : (z.toNat:ℤ) = z := Int.toNat_of_nonneg hzp.le
    have he' : (z.toNat:ℝ) = (z:ℝ) := by rw [← Int.cast_natCast, he]
    have hn : 0 < z.toNat := by omega
    have hun : u z.toNat ≠ 0 := by rw [he']; exact right_ne_zero_of_mul hu
    exact ⟨z.toNat, hOut _ hn hun, hun, he⟩
  · intro n hn hu
    have hi := hIn n (by exact_mod_cast hA n hn) hu
    rw [Int.cast_natCast, weight_inside hi.1 hi.2, one_mul]

lemma amp_support (hψ : Window ψ) (hm : 0 < M) (h : amp ψ M t ≠ 0) :
    M/2 ≤ t ∧ t ≤ 3*M := by
  have hi : t/M ∈ Set.Icc (1/2 : ℝ) 3 := by
    by_contra hu
    exact h (hψ.supp _ hu)
  have hlo := (le_div_iff₀ hm).mp hi.1
  exact ⟨by linarith, (div_le_iff₀ hm).mp hi.2⟩

lemma inside (s : Span M a b) (hm : 0 < M) (h : M/2 ≤ t ∧ t ≤ 3*M) :
    a < t ∧ t < b := by
  constructor <;> linarith [s.a₁,s.b₀,h.1,h.2]

/-- The original sum. Even when M/2 or 3M is an integer there is
no lost half-weight, since both lie strictly inside the transform interval. -/
theorem original_star (hψ : Window ψ) {m : ℕ} (hm : 1 ≤ m) (s : Span m a b)
    (x : ℝ) (c k : ℕ) :
    starSum a b (fun t ↦ (amp ψ m t:ℂ) * wave (phase (x*k/c) t)) =
      B ψ m x c k := by
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  let u : ℝ → ℂ := fun t ↦ (amp ψ m t:ℂ) * wave (phase (x*k/c) t)
  have hu : ∀ t, u t ≠ 0 → (m:ℝ)/2 ≤ t ∧ t ≤ 3*m := by
    intro t ht
    apply amp_support hψ hm'
    intro hz
    exact ht (by simp [u,hz])
  refine (star_positive (s.ap hm') u (Icc 1 (3*m)) (fun n hn ↦ (mem_Icc.mp hn).1)
    (fun t _ ht ↦ inside s hm' (hu t ht)) ?_).trans ?_
  · intro n hn hne
    exact mem_Icc.mpr ⟨hn, by exact_mod_cast (hu n hne).2⟩
  · apply sum_congr rfl
    intro n _
    simp only [u, amp, phase]
    rw [show x*k/c/n = x*k/((n:ℝ)*c) by simp only [div_eq_mul_inv, mul_inv_rev]; ring]

/-- The main part of the dual transform is supported in the positive
interval `dual (F/M)`. -/
lemma dual_support (d : Data M F Y) {l : ℝ} (hl : 0 < l)
    (ht : M/2 ≤ point Y (-l) ∧ point Y (-l) ≤ 3*M) :
    (F/M)/128 ≤ l ∧ l ≤ 128*(F/M) := by
  have hm := d.mp
  have hf := d.fp
  have hy := d.yp
  have he : (point Y (-l))^2 * l = Y := by
    rw [point, neg_neg, Real.sq_sqrt (by positivity), div_mul_cancel₀ _ hl.ne']
  have hp := point_pos hy (neg_lt_zero.mpr hl)
  constructor
  · apply (mul_le_mul_iff_left₀ (show 0 < (3*M)^2 by positivity)).mp
    calc
      _ ≤ M*F/8 := by field_simp; norm_num
      _ ≤ Y := d.lo
      _ = l * point Y (-l) ^ 2 := by rw [mul_comm]; exact he.symm
      _ ≤ _ := by gcongr; exact ht.2
  · apply (mul_le_mul_iff_left₀ (show 0 < (M/2)^2 by positivity)).mp
    calc
      _ ≤ l * point Y (-l) ^ 2 := by gcongr; exact ht.1
      _ = Y := by rw [mul_comm]; exact he
      _ ≤ 32*M*F := d.hi
      _ = _ := by field_simp; ring

def reflected (ψ : ℝ → ℝ) (M Y : ℝ) (l : ℝ) : ℂ :=
  transformed (phase Y) (hess Y) (amp ψ M) (point Y) (-l)

theorem reflected_star (hψ : Window ψ) (d : Data M F Y) (s : Span M a b) :
    starSum (grad Y a) (grad Y b)
      (transformed (phase Y) (hess Y) (amp ψ M) (point Y)) =
    ∑ l ∈ dual (F/M), reflected ψ M Y l := by
  have hm := d.mp
  have hy := d.yp
  have hs : ∀ l, reflected ψ M Y l ≠ 0 →
      M/2 ≤ point Y (-l) ∧ point Y (-l) ≤ 3*M := by
    intro l hl
    apply amp_support hψ hm
    intro hz
    exact hl (by simp [reflected, transformed, hz])
  rw [star_reflect]
  apply star_positive (neg_pos.mpr (grad_neg hy (s.bp hm))) (reflected ψ M Y)
  · intro l hl
    exact (mem_Icc.mp (mem_filter.mp hl).1).1
  · intro l hl hn
    obtain ⟨hlo,hhi⟩ := inside s hm (hs l hn)
    have hl' := neg_lt_zero.mpr hl
    have h₁ := grad_lt hy (point_pos hy hl') hhi
    have h₂ := grad_lt hy (s.ap hm) hlo
    rw [grad_point hy hl'] at h₁ h₂
    exact ⟨by linarith,by linarith⟩
  · intro l hl hn
    obtain ⟨hlo,hhi⟩ := dual_support d (by exact_mod_cast hl : 0 < (l:ℝ)) (hs l hn)
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hl,Nat.le_floor hhi⟩,hlo⟩

end RootSieve.VD
