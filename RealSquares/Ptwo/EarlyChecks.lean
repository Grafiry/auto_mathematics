import Ptwo.EarlyOuter

/-! The finite verifications are split only to bound reduction memory.
The sum recombination is a theorem about arbitrary natural functions. -/

namespace Ptwo.Early.Calc

def segment (v : Run) (a n : ℕ) := sumN (fun i => bill v (a+i)) n

theorem append (v : Run) (a n : ℕ) :
    sumN (bill v) (a+n) = sumN (bill v) a + segment v a n := by
  induction n with
  | zero => simp [segment,sumN]
  | succ n ih =>
    rw [Nat.add_succ,sumN,ih,segment,segment,sumN,Nat.add_assoc]

theorem extend {v : Run} {a n u t : ℕ} (hu : sumN (bill v) a = u)
    (ht : segment v a n = t) :
    sumN (bill v) (a+n) = u+t := by rw [append,hu,ht]

theorem glue {v : Run} {a n u t a' s' : ℕ} (hu : sumN (bill v) a = u)
    (ht : segment v a n = t) (hi : a+n = a') (hs : u+t = s') : sumN (bill v) a' = s' := by
  rw [← hi,← hs]
  exact extend hu ht

theorem emptyRun (v : Run) : sumN (bill v) 0 = 0 := rfl

theorem rangeEq (f : ℕ → ℕ) (n : ℕ) : sumN f n = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp [sumN]
  | succ n ih => rw [sumN,ih,Finset.sum_range_succ]
end Ptwo.Early.Calc
