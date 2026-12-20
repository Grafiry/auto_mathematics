import Ptwo.FullLog
import Ptwo.FullKernel

/-! A common enclosure of every weight between two rational grid nodes. -/

noncomputable section
open Real Finset Ptwo.Fixed
namespace Ptwo.Full.Table

structure Mesh (r : ℝ) (b p : ℕ) : Prop where
  hr : 0 ≤ r
  hb : 0 < b
  hp : 0 < p
  lo : (p:ℝ) ≤ b*exp r
  hi : b*exp r < ((p+1:ℕ):ℝ)
  small : p/b ≤ 32768

variable {r k c : ℝ} {b p d n : ℕ}

def coef (d : ℕ) : ℝ := if Squarefree d then 1/(d.totient:ℝ) else 0

theorem unit_bounds (hd : 1 ≤ d) (hu : d ≤ 32768) :
    value (unit d) ≤ coef d ∧ coef d ≤ value (unit d)+value 1 := by
  unfold unit coef
  rw [den_ok hd hu]
  split
  · exact ⟨floor_unit _, by rw [← value_add]; exact ceil_unit _⟩
  · simp [nonneg]

theorem value_sum {α : Type*} (A : Finset α) (f : α → ℕ) :
    value (∑ i ∈ A, f i) = ∑ i ∈ A, value (f i) := by
  simp only [value,Nat.cast_sum,div_eq_mul_inv,sum_mul]

theorem value_mon (n b p k : ℕ) :
    ∑ d ∈ Icc 1 n, value (unit d) * ((b:ℝ)*d/p)^k =
      value (mon n k) * ((b:ℝ)/p)^k := by
  rw [mon,value_sum,sum_mul]
  refine sum_congr rfl fun d _ => ?_
  simp only [value,Nat.cast_mul,Nat.cast_pow]
  rw [div_pow, mul_pow, div_pow]
  ring

theorem value_floor {n d : ℕ} (hd : 0 < d) :
    value (n/d) ≤ (n:ℝ)/d/S ∧ (n:ℝ)/d/S ≤ value (n/d+1) := by
  unfold value
  refine ⟨div_le_div_of_nonneg_right (floor_le n hd) scale_pos.le,
    div_le_div_of_nonneg_right ?_ scale_pos.le⟩
  rw [div_le_iff₀ (by positivity)]
  exact_mod_cast (show n ≤ (n/d+1)*d by rw [add_mul,one_mul]; exact (Nat.lt_div_mul_add hd).le)

theorem mon_bounds {p D : ℕ} (hp : 0 < p) (hD : 0 < D) (a n b k : ℕ) :
    value (a*mon n k*b^k/(D*p^k)) ≤
      (a:ℝ)/D * (value (mon n k) * ((b:ℝ)/p)^k) ∧
    (a:ℝ)/D * (value (mon n k) * ((b:ℝ)/p)^k) ≤
      value (a*mon n k*b^k/(D*p^k)+1) := by
  have h := value_floor (n:=a*mon n k*b^k) (d:=D*p^k) (by positivity)
  have he : ((a*mon n k*b^k:ℕ):ℝ) / (D*p^k:ℕ) / S =
      (a:ℝ)/D * (value (mon n k) * ((b:ℝ)/p)^k) := by
    unfold value
    push_cast
    have := scale_pos
    rw [div_pow]
    field_simp
  rwa [he] at h

theorem pre_zero (n : ℕ) :
    value (pre n).m0 = ∑ d ∈ Icc 1 n, value (unit d) := by
  simp [pre,mon,value_sum]

namespace Mesh
variable (h : Mesh r b p)
include h

theorem floor_eq : ⌊exp r⌋₊ = p/b := by
  apply le_antisymm
  · rw [← Nat.lt_succ_iff, ← Nat.mul_lt_mul_left h.hb]
    have he := Nat.lt_mul_of_div_lt (a:=p) (Nat.lt_succ_self (p/b)) h.hb
    rw [Nat.mul_comm _ b] at he
    have hl : (b:ℝ)*⌊exp r⌋₊ < ↑(p+1:ℕ) :=
      (mul_le_mul_of_nonneg_left (Nat.floor_le (exp_pos _).le) (Nat.cast_nonneg b)).trans_lt h.hi
    have ht : b*⌊exp r⌋₊ < p+1 := by exact_mod_cast hl
    omega
  · refine Nat.le_floor ?_
    apply le_of_mul_le_mul_left _ (show 0 < (b:ℝ) by exact_mod_cast h.hb)
    exact le_trans (by exact_mod_cast Nat.mul_div_le p b) h.lo

theorem atom_range (hd : d ∈ Icc 1 (p/b)) :
    0 < (d:ℝ) ∧ (d:ℝ) ≤ exp r ∧ (b:ℝ)*d/p ≤ 1 ∧
      (b:ℝ)*d/(p+1) ≤ (d:ℝ)/exp r ∧ (d:ℝ)/exp r ≤ (b:ℝ)*d/p := by
  obtain ⟨hd₀,hd₁⟩ := mem_Icc.mp hd
  have hp : 0 < (p:ℝ) := by exact_mod_cast h.hp
  have hb : 0 < (b:ℝ) := by exact_mod_cast h.hb
  have hde : d ≤ ⌊exp r⌋₊ := h.floor_eq.symm ▸ hd₁
  refine ⟨by exact_mod_cast hd₀, (Nat.cast_le.mpr hde).trans (Nat.floor_le (exp_pos _).le),
    (div_le_one hp).mpr ?_, (div_le_div_iff₀ (by positivity) (exp_pos _)).mpr ?_,
    (div_le_div_iff₀ (exp_pos _) hp).mpr ?_⟩
  · have ht := (Nat.le_div_iff_mul_le h.hb).mp hd₁
    rw [mul_comm]
    exact_mod_cast ht
  · have hhi := h.hi
    push_cast at hhi
    nlinarith only [mul_le_mul_of_nonneg_left hhi.le (Nat.cast_nonneg (α:=ℝ) d)]
  · nlinarith only [mul_le_mul_of_nonneg_left h.lo (Nat.cast_nonneg (α:=ℝ) d)]

theorem repr (k c : ℝ) :
    F k c r = ∑ d ∈ Icc 1 (p/b), coef d * kernel k c r (log d) := by
  rw [F,Gram.G,support,h.floor_eq,sum_filter]
  exact sum_congr rfl fun d _ => by simp [coef,weight,ite_mul]

theorem lower (hc : 0 ≤ c) (f : ℕ → ℝ)
    (hf : ∀ d ∈ Icc 1 (p/b), f d ≤ kernel k c r (log d)) :
    ∑ d ∈ Icc 1 (p/b), value (unit d) * f d ≤ F k c r := by
  rw [h.repr k c]
  refine sum_le_sum fun d hd => ?_
  have h₁ := unit_bounds (mem_Icc.mp hd).1 ((mem_Icc.mp hd).2.trans h.small)
  exact (mul_le_mul_of_nonneg_left (hf d hd) (nonneg _)).trans
    (mul_le_mul_of_nonneg_right h₁.1 (kernel_nonneg hc _ _ _))

theorem upper (hc : 0 ≤ c) (f : ℕ → ℝ)
    (hf : ∀ d ∈ Icc 1 (p/b), kernel k c r (log d) ≤ f d) :
    F k c r ≤ (∑ d ∈ Icc 1 (p/b), value (unit d) * f d) + value (p/b) := by
  rw [h.repr k c]
  have hsum : ∑ _ ∈ Icc 1 (p/b), value 1 = value (p/b) := by
    rw [← value_sum]
    simp [Nat.card_Icc]
  rw [← hsum, ← sum_add_distrib]
  refine sum_le_sum fun d hd => ?_
  have h₁ := unit_bounds (mem_Icc.mp hd).1 ((mem_Icc.mp hd).2.trans h.small)
  have h₂ : kernel k c r (log d) ≤ 1 := by
    unfold kernel
    exact (one_div_le_one_div_of_le zero_lt_one (le_add_of_nonneg_right (by positivity))).trans_eq
      (one_div_one)
  refine (mul_le_mul_of_nonneg_right h₁.2 (kernel_nonneg hc _ _ _)).trans ?_
  rw [add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (hf d hd) (nonneg _))
    (mul_le_of_le_one_right (nonneg _) h₂)

end Mesh
end Ptwo.Full.Table
