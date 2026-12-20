import SqrtBound.ReduceCauchy
import SqrtBound.Divisors

/-!
# Sign separation and a divisor bound for the diagonal

Interchanging the two coordinates in both pairs reverses the sign of the
difference and conjugates the sum. For the zero difference we fix n₁
and h₂. Every solution has h₁ dividing n₁ h₂, and then n₂ is unique.
-/

noncomputable section
open Finset
open scoped ComplexConjugate
namespace RootSieve.Reduce

variable {M N H : ℕ} {ψ : ℝ → ℝ} {b : ℕ → ℂ}

def positivePairs (H : ℕ) (p : Pair) :=
  (hs H).filter (fun q => q.2*p.1 < q.1*p.2)

def equalPairs (H : ℕ) (p : Pair) :=
  (hs H).filter (fun q => q.1*p.2 = q.2*p.1)

def positivePart (ψ : ℝ → ℝ) (M H : ℕ) (x : ℝ) (p : Pair) : ℂ :=
  ∑ q ∈ positivePairs H p, core ψ M x p q

def zeroCount (N H : ℕ) : ℝ := ∑ p ∈ ns N, ((equalPairs H p).card : ℝ)

def positiveTotal (ψ : ℝ → ℝ) (M N H : ℕ) (x : ℝ) : ℝ :=
  ∑ p ∈ ns N, ‖positivePart ψ M H x p‖

private theorem sum_swap {α : Type*} [AddCommMonoid α] (A : Finset ℕ) (g : Pair → α) :
    ∑ p ∈ A ×ˢ A, g p.swap = ∑ p ∈ A ×ˢ A, g p := by
  rw [sum_product, sum_product_right]
  rfl

private theorem core_swap (ψ : ℝ → ℝ) (M : ℕ) (x : ℝ) (p q : Pair) :
    conj (core ψ M x p.swap q.swap) = core ψ M x p q := by
  simp only [core, cross, map_sum, map_mul, Complex.conj_ofReal, starRingEnd_self_apply,
    Prod.fst_swap, Prod.snd_swap, mul_comm (conj _)]

private theorem sign_split (ψ : ℝ → ℝ) (M H : ℕ) (x : ℝ) (p : Pair) :
    ∑ q ∈ hs H, core ψ M x p q =
      (∑ q ∈ equalPairs H p, core ψ M x p q) +
        positivePart ψ M H x p + conj (positivePart ψ M H x p.swap) := by
  have hn : conj (positivePart ψ M H x p.swap) =
      ∑ q ∈ hs H, if q.1*p.2 < q.2*p.1 then core ψ M x p q else 0 := by
    rw [positivePart, positivePairs, sum_filter, map_sum]
    unfold hs
    rw [← sum_swap (Icc 1 H) (fun q =>
      conj (if q.2*p.swap.1 < q.1*p.swap.2 then core ψ M x p.swap q else 0))]
    refine sum_congr rfl fun q _ => ?_
    simp only [Prod.fst_swap, Prod.snd_swap, apply_ite (conj : ℂ →+* ℂ),
      core_swap, map_zero]
  rw [hn, positivePart, positivePairs, equalPairs, sum_filter, sum_filter, ← sum_add_distrib,
    ← sum_add_distrib]
  refine sum_congr rfl fun q _ => ?_
  rcases lt_trichotomy (q.1*p.2) (q.2*p.1) with h|h|h
  · simp [h, h.ne, h.not_gt]
  · simp [h]
  · simp [h, h.ne', h.not_gt]

theorem core_le (hψ : Window ψ) (hψ₁ : ∀ v, ψ v ≤ 1) (M : ℕ) (x : ℝ) (p q : Pair) :
    ‖core ψ M x p q‖ ≤ 3*(M:ℝ) := by
  calc
    _ ≤ ∑ _ ∈ Icc 1 (3*M), (1:ℝ) := by
      refine norm_sum_le_of_le _ fun m _ => ?_
      simpa [cross, Complex.norm_real, Real.norm_of_nonneg (hψ.nonneg _)] using
        hψ₁ ((m:ℝ)/M)
    _ = _ := by simp [Nat.card_Icc]

private theorem split_bound (hψ : Window ψ) (hψ₁ : ∀ v, ψ v ≤ 1)
    (M H : ℕ) (x : ℝ) (p : Pair) :
    ‖∑ q ∈ hs H, core ψ M x p q‖ ≤
      (equalPairs H p).card * (3*(M:ℝ)) + ‖positivePart ψ M H x p‖ +
        ‖positivePart ψ M H x p.swap‖ := by
  rw [sign_split]
  refine (norm_add_le _ _).trans (add_le_add ?_ (Complex.norm_conj _).le)
  refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
  simpa using norm_sum_le_of_le (equalPairs H p)
    (fun q _ => core_le hψ hψ₁ M x p q)

theorem energy_split (hψ : Window ψ) (hψ₁ : ∀ v, ψ v ≤ 1)
    (M N H : ℕ) (x : ℝ) (hb : UnitCoeffs b) :
    energy ψ M N H x b ≤ zeroCount N H * (3*M) + 2 * positiveTotal ψ M N H x := by
  refine (energy_le hψ M N H x hb).trans ?_
  refine (sum_le_sum (s:=ns N) (fun p _ => split_bound hψ hψ₁ M H x p)).trans_eq ?_
  rw [sum_add_distrib, sum_add_distrib, ← sum_mul]
  unfold zeroCount positiveTotal ns
  rw [sum_swap (box N) (fun p => ‖positivePart ψ M H x p‖)]
  ring

private theorem zero_reorder (N H : ℕ) :
    zeroCount N H = ∑ n ∈ box N, ∑ h ∈ Icc 1 H,
      ((((Icc 1 H) ×ˢ (box N)).filter (fun z => z.1*z.2 = h*n)).card : ℝ) := by
  simp only [zeroCount, ns, equalPairs, hs, card_filter, Nat.cast_sum, sum_product]
  refine sum_congr rfl fun n _ => ?_
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]

private theorem zero_fiber {T Y : ℝ} (hb : DivBudget T Y) (hN : 1 ≤ N)
    (hsmall : ((2*N*H : ℕ):ℝ) ≤ T^8) {n h : ℕ} (hn : n ∈ box N) (hh : h ∈ Icc 1 H) :
    ((((Icc 1 H) ×ˢ (box N)).filter (fun z => z.1*z.2 = h*n)).card : ℝ) ≤ Y := by
  obtain ⟨h₁, h₂⟩ := mem_Ico.mp hn
  obtain ⟨h₃, h₄⟩ := mem_Icc.mp hh
  have hp : h*n ≠ 0 := Nat.ne_of_gt (Nat.mul_pos h₃ (hN.trans h₁))
  have ht : h*n ≤ 2*N*H := by rw [Nat.mul_comm h n]; exact Nat.mul_le_mul h₂.le h₄
  refine le_trans ?_ (hb (h*n) hp ((Nat.cast_le.mpr ht).trans hsmall))
  rw [Nat.cast_le]
  apply card_le_card_of_injOn Prod.fst
  · intro z hz
    exact Nat.mem_divisors.mpr ⟨⟨z.2, (mem_filter.mp hz).2.symm⟩, hp⟩
  · intro z hz w hw e
    have hpz : 1 ≤ z.1 := (mem_Icc.mp (mem_product.mp (mem_filter.mp hz).1).1).1
    have he : z.1*z.2 = w.1*w.2 := (mem_filter.mp hz).2.trans (mem_filter.mp hw).2.symm
    rw [← e] at he
    exact Prod.ext e (Nat.eq_of_mul_eq_mul_left hpz he)

theorem zero_count {T Y : ℝ} (hb : DivBudget T Y) (hN : 1 ≤ N)
    (hsmall : ((2*N*H : ℕ):ℝ) ≤ T^8) :
    zeroCount N H ≤ (N:ℝ)*H*Y := by
  rw [zero_reorder]
  calc
    _ ≤ ∑ _ ∈ box N, ∑ _ ∈ Icc 1 H, Y :=
      sum_le_sum fun _ hn => sum_le_sum fun _ hh => zero_fiber hb hN hsmall hn hh
    _ = _ := by simp [Nat.card_Icc, box_card, mul_assoc]

end RootSieve.Reduce
