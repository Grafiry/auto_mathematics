import Ptwo.FullTableCalc

/-! Reconstruction of every fixed-point prefix from the recurrence. -/

open Ptwo.Fixed Finset
namespace Ptwo.Full.Table

def hm (n : ℕ) := ∑ d ∈ Icc 1 n, S/d

def mon (n k : ℕ) := ∑ d ∈ Icc 1 n, unit d * d^k

def pre (n : ℕ) : Prefix :=
  ⟨mon n 0,mon n 1,mon n 2,mon n 3,mon n 6,mon n 9⟩

theorem hm_succ (n : ℕ) : hm (n+1) = hm n + S/(n+1) :=
  sum_Icc_succ_top (by omega) _

theorem mon_succ (n k : ℕ) : mon (n+1) k = mon n k + unit (n+1) * (n+1)^k :=
  sum_Icc_succ_top (by omega) _

theorem push_prefix (n : ℕ) : push (pre n) (n+1) = pre (n+1) := by
  simp [pre,push,mon_succ]

theorem shift_div (n : ℕ) {b : ℕ} (hb : 0 < b) :
    (n+1)/b = if (n+1)%b = 0 then n/b + 1 else n/b := by
  have h := Nat.mod_add_div n b
  have h' := Nat.mod_add_div (n+1) b
  have hlo := Nat.mod_lt n hb
  have hhi := Nat.mod_lt (n+1) hb
  have hl : n/b ≤ (n+1)/b := Nat.div_le_div_right (by omega)
  have hu : (n+1)/b ≤ n/b+1 := by
    rw [Nat.div_le_iff_le_mul hb, add_mul, one_mul, mul_comm (n/b)]
    omega
  split
  · rename_i he
    by_contra! hne
    have h₀ : (n+1)/b = n/b := by omega
    rw [h₀] at h'
    omega
  · rename_i he
    by_contra! hne
    have h₀ : (n+1)/b = n/b + 1 := by omega
    rw [h₀, mul_add, mul_one] at h'
    omega

theorem step_prefix (n : ℕ) {b : ℕ} (hb : 0 < b) :
    step (pre (n/b)) b (n+1) = pre ((n+1)/b) := by
  rw [step,shift_div n hb]
  split
  · exact push_prefix _
  · rfl

theorem audit_spec (b e lo : ℕ) (hb : 0 < b) (m n : ℕ)
    (h : audit b e lo m (n+1) (hm n) (pre (n/b)) = true)
    (p : ℕ) (hp : n < p) (hu : p ≤ n+m) (hl : lo ≤ p) :
    pass (pre (p/b)) b e p (hm p) = true := by
  induction m generalizing n with
  | zero => omega
  | succ m ih =>
    rw [audit] at h
    simp only [step_prefix _ hb,← hm_succ,Bool.and_eq_true] at h
    rcases (show n+1 ≤ p from hp).eq_or_lt with he|he
    · subst p
      simpa [not_lt.mpr hl] using h.1
    · exact ih (n+1) h.2 he (by omega)

theorem pass_of_check {b e lo m : ℕ} (hb : 0 < b)
    (h : audit b e lo m 1 0 init = true)
    (p : ℕ) (hp : 0 < p) (hu : p ≤ m) (hl : lo ≤ p) :
    pass (pre (p/b)) b e p (hm p) = true := by
  have he : pre 0 = init := by simp [pre,init,mon]
  exact audit_spec b e lo hb m 0 (by simpa [hm,he] using h) p hp (by simpa) hl

end Ptwo.Full.Table
