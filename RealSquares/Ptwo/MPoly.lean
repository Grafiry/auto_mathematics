import Ptwo.MVerify
import Ptwo.DickPoly

noncomputable section
open Set
namespace Ptwo.MTable
def p (f : ℕ → ℤ) (t : ℝ) :=
  (f 0:ℝ) + f 1*t + f 2*t^2 + f 3*t^3 + f 4*t^4 + f 5*t^5

def P (i : ℕ) := p (A i)
def Pd (i : ℕ) (t : ℝ) :=
  (A i 1:ℝ) + 2*A i 2*t + 3*A i 3*t^2 + 4*A i 4*t^3 + 5*A i 5*t^4

lemma dP (i : ℕ) (t : ℝ) : HasDerivAt (P i) (Pd i t) t := by
  have h := hasDerivAt_id' t
  have h₁ := (h.const_mul (A i 1:ℝ)).const_add (A i 0:ℝ)
  have h₂ := (h.pow 2).const_mul (A i 2:ℝ)
  have h₃ := (h.pow 3).const_mul (A i 3:ℝ)
  have h₄ := (h.pow 4).const_mul (A i 4:ℝ)
  have h₅ := (h.pow 5).const_mul (A i 5:ℝ)
  convert! ((((h₁.add h₂).add h₃).add h₄).add h₅) using 1
  unfold Pd
  norm_num
  ring

lemma j_eq (i : ℕ) (t : ℝ) : p (D i) t = DickTable.poly (DickTable.raw i) t := by
  unfold p D DickTable.poly DickTable.c
  norm_num
  ring

lemma delayedM_eq (i : ℕ) (t : ℝ) :
    p (delayedM i) t = if i < 512 then 0 else P (i-512) t := by
  by_cases hi : i < 512 <;> simp [P,p,delayedM,hi]
lemma delayedD_eq (i : ℕ) (t : ℝ) :
    p (delayedD i) t = if i < 512 then 0 else DickTable.poly (DickTable.raw (i-512)) t := by
  rw [← j_eq]
  by_cases hi : i < 512 <;> simp [p,delayedD,hi]

lemma poly_residual (i : ℕ) (t : ℝ) :
    p (R i) t = 4*(((i:ℝ)+t)*Pd i t - (1.5*P i t -
      p (delayedM i) t + DickTable.poly (DickTable.raw (i-32)) t / 4 - p (delayedD i) t)) := by
  rw [← j_eq]
  have ha : A i 6 = 0 := by simp [A]
  unfold P p R Pd
  push_cast
  norm_num [ha]
  ring

lemma poly_abs (f : ℕ → ℤ) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    |p f t| ≤ (((f 0).natAbs+(f 1).natAbs+(f 2).natAbs+(f 3).natAbs+
      (f 4).natAbs+(f 5).natAbs:ℕ):ℝ) := by
  have h₁ (a : ℤ) : |(a:ℝ)| = a.natAbs := by
    rw [← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]
  have h (a : ℤ) (k : ℕ) : |(a:ℝ)*t^k| ≤ a.natAbs := by
    rw [abs_mul,h₁,abs_pow,abs_of_nonneg ht.1]
    exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ ht.1 ht.2)
  have add {x y b c : ℝ} (hx : |x| ≤ b) (hy : |y| ≤ c) :
      |x+y| ≤ b+c := (abs_add_le _ _).trans (add_le_add hx hy)
  unfold p
  simp only [Nat.cast_add]
  exact add (add (add (add (add (h₁ _).le (by simpa using h (f 1) 1))
    (h _ 2)) (h _ 3)) (h _ 4)) (h _ 5)

lemma base {i : ℕ} (hi : i < 32) (t : ℝ) : P i t = 0 := by
  have h := ok (i:=i) (by omega)
  simp only [check,ite_eq_left hi,Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨h₀,h₁⟩,h₂⟩,h₃⟩,h₄⟩,h₅⟩ := h
  simp [P,p,h₀,h₁,h₂,h₃,h₄,h₅]

lemma step {i : ℕ} (hi : 32 ≤ i) (hi' : i < 4096) :
    P i 0 = P (i-1) 1 ∧ ∀ t ∈ Icc (0:ℝ) 1,
      |((i:ℝ)+t)*Pd i t - (1.5*P i t - p (delayedM i) t +
        DickTable.poly (DickTable.raw (i-32)) t/4 - p (delayedD i) t)| ≤ 7750000 := by
  have h := ok hi'
  simp only [check,ite_eq_right (not_lt.mpr hi), Bool.and_eq_true, beq_iff_eq,
    decide_eq_true_eq] at h
  constructor
  · have h₁ := h.1
    simp [P,p,h₁,atOne]
  · intro t ht
    have hv := (poly_abs (R i) ht).trans (Nat.cast_le.mpr h.2)
    rw [poly_residual,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4)] at hv
    norm_num at hv
    linarith only [hv]
end Ptwo.MTable
