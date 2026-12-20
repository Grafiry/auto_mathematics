/-! A bounded binary recursion. This keeps the depth of each kernel reduction
logarithmic in the size of the range. -/
namespace Ptwo
def checkTree (f : Nat → Bool) (start : Nat) : Nat → Bool
  | 0 => f start
  | k+1 => checkTree f (start*2) k && checkTree f (start*2+1) k

theorem checkTree_imp {f : Nat → Bool} {start k : Nat}
    (h : checkTree f start k = true) {i : Nat}
    (hl : start*2^k ≤ i) (hu : i < (start+1)*2^k) : f i = true := by
  induction k generalizing start with
  | zero =>
    simp only [Nat.pow_zero,Nat.mul_one] at hl hu
    have hi : i = start := by omega
    exact hi.symm ▸ (show f start = true from h)
  | succ k ih =>
    rw [checkTree, Bool.and_eq_true] at h
    rw [Nat.pow_succ',← Nat.mul_assoc] at hl hu
    by_cases hc : i < (start*2+1)*2^k
    · exact ih h.1 hl hc
    · rw [Nat.add_mul,Nat.one_mul] at hu
      apply ih h.2 (Nat.le_of_not_lt hc)
      rw [show start*2+1+1 = start*2+2 by omega]
      exact hu

theorem check_all {f : Nat → Bool} {k : Nat}
    (h : checkTree f 0 k = true) {i : Nat} (hi : i < 2^k) : f i = true :=
  checkTree_imp h (by simp) (by simpa using hi)
end Ptwo
