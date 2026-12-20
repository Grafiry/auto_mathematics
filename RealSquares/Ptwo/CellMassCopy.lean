import Ptwo.CellMassFlow

/-!
# Copying the squarefree support when a new prime is admitted

The original copy omits the new prime. Its disjoint multiple contains
that prime once. Marginals whose labels are coprime to p use both
copies; marginals divisible by p use only the second copy.
-/

noncomputable section
open Finset
namespace Ptwo.CellMass

def adjoin (p : ℕ) (S : Finset ℕ) := S ∪ S.image (p * ·)

def Fresh (S : Finset ℕ) (p : ℕ) := ∀ d ∈ S, ¬p ∣ d

variable {p q n : ℕ} {S : Finset ℕ} {f : ℕ → ℝ → ℝ}

theorem sum_adjoin (hp : 0 < p) (hs : Fresh S p) (a : ℕ → ℝ) :
    ∑ d ∈ adjoin p S, a d = (∑ d ∈ S, a d) + ∑ d ∈ S, a (p*d) := by
  have hd : Disjoint S (S.image (p * ·)) := by
    refine disjoint_left.mpr fun d hd h => ?_
    obtain ⟨b,_,rfl⟩ := mem_image.mp h
    exact hs _ hd (dvd_mul_right _ _)
  rw [adjoin, sum_union hd, sum_image]
  exact fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hp h

theorem J_adjoin (hp : 0 < p) (hs : Fresh S p) (hq : q.Coprime p) (a : ℕ → ℝ) :
    Gram.J (adjoin p S) a q = Gram.J S (fun d => a d + a (p*d)) q := by
  unfold Gram.J
  rw [sum_filter, sum_adjoin hp hs, sum_filter, ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun d _ => ?_
  simp only [hq.dvd_mul_left]
  split <;> simp

theorem J_adjoin_new (hp : 0 < p) (hs : Fresh S p) (q : ℕ) (a : ℕ → ℝ) :
    Gram.J (adjoin p S) a (p*q) = p * Gram.J S (fun d => a (p*d)) q := by
  unfold Gram.J
  rw [sum_filter, sum_adjoin hp hs, Nat.cast_mul, mul_assoc]
  have he : ∑ d ∈ S, (if p*q ∣ d then a d else 0) = 0 := by
    refine sum_eq_zero fun d hd => ?_
    exact ite_eq_right (fun he => hs d hd ((dvd_mul_right p q).trans he))
  rw [he, zero_add, sum_filter]
  simp only [Nat.mul_dvd_mul_iff_left hp]

def marg (S : Finset ℕ) (f : ℕ → ℝ → ℝ) (q : ℕ) (r : ℝ) :=
  Gram.J S (fun d => f d r) q

def update (n p : ℕ) (f : ℕ → ℝ → ℝ) (d : ℕ) (r : ℝ) :=
  if p ∣ d then gain n (T p) (f (d/p)) (right p) r else f d r

theorem update_old (n : ℕ) (hs : Fresh S p) {d : ℕ} (hd : d ∈ S) (f : ℕ → ℝ → ℝ) :
    update n p f d = f d := by
  funext r
  rw [update, ite_eq_right (hs d hd)]

theorem update_new (n : ℕ) (hp : 0 < p) (d : ℕ) (f : ℕ → ℝ → ℝ) :
    update n p f (p*d) = gain n (T p) (f d) (right p) := by
  funext r
  rw [update, ite_eq_left (dvd_mul_right p d), Nat.mul_div_cancel_left d hp]

theorem marg_cont (hf : ∀ d ∈ S, Continuous (f d)) (q : ℕ) : Continuous (marg S f q) :=
  continuous_const.mul
    (continuous_finsetSum _ fun d hd => hf d (mem_filter.mp hd).1)

theorem gain_marg (hf : ∀ d ∈ S, Continuous (f d)) (n p q : ℕ) (r : ℝ) :
    gain n (T p) (marg S f q) (right p) r =
      Gram.J S (fun d => gain n (T p) (f d) (right p) r) q := by
  unfold marg Gram.J
  rw [gain_mul n (T p) (fun t => ∑ d ∈ S with q ∣ d, f d t)]
  rw [gain_sum (T_pos _) _ f (fun d hd => hf d (mem_filter.mp hd).1)]

theorem marg_old (hp : 0 < p) (hs : Fresh S p) (hf : ∀ d ∈ S, Continuous (f d))
    (hq : q.Coprime p) (n : ℕ) (r : ℝ) :
    marg (adjoin p S) (update n p f) q r =
      marg S f q r + gain n (T p) (marg S f q) (right p) r := by
  rw [gain_marg hf]
  unfold marg
  rw [J_adjoin hp hs hq]
  unfold Gram.J
  rw [← mul_add, ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun d hd => ?_
  simp only [update_old n hs (mem_filter.mp hd).1, update_new n hp]

theorem marg_new (hp : 0 < p) (hs : Fresh S p) (hf : ∀ d ∈ S, Continuous (f d))
    (q n : ℕ) (r : ℝ) :
    marg (adjoin p S) (update n p f) (p*q) r =
      p * gain n (T p) (marg S f q) (right p) r := by
  rw [gain_marg hf]
  unfold marg
  rw [J_adjoin_new hp hs]
  simp only [update_new n hp]

end Ptwo.CellMass
