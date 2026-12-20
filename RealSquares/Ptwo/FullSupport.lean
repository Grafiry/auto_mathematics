import Ptwo.FullDefs
import Mathlib.Tactic.FieldSimp

/-! Support, monotonicity, positivity, and conversion to the sieve norms. -/

noncomputable section
open Finset Real
namespace Ptwo.Full

variable {r s k c c' : ℝ} {d : ℕ}

theorem mem_support : d ∈ support r ↔ Squarefree d ∧ (d:ℝ) ≤ exp r := by
  rw [support,mem_filter,mem_Icc,Nat.le_floor_iff (exp_pos _).le]
  exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨Nat.pos_of_ne_zero h.1.ne_zero,h.2⟩,h.1⟩⟩

theorem support_pos (hd : d ∈ support r) : 0 < d :=
  Nat.pos_of_ne_zero (mem_support.mp hd).1.ne_zero

theorem support_mono : Monotone support := by
  intro r s hrs d hd
  exact mem_support.mpr ⟨(mem_support.mp hd).1,
    (mem_support.mp hd).2.trans (exp_le_exp.mpr hrs)⟩

theorem one_mem (hr : 0 ≤ r) : 1 ∈ support r :=
  mem_support.mpr ⟨squarefree_one,by simpa using one_le_exp hr⟩

theorem support_neg (hr : r < 0) : support r = ∅ := by
  refine eq_empty_of_forall_notMem fun d hd => ?_
  have h₁ : (1:ℝ) ≤ d := by exact_mod_cast support_pos hd
  exact (not_le.mpr (exp_lt_one_iff.mpr hr)) (h₁.trans (mem_support.mp hd).2)

theorem support_zero : support 0 = {1} := by
  ext d
  rw [mem_singleton]
  constructor
  · intro hd
    have he := (mem_support.mp hd).2
    rw [exp_zero] at he
    exact le_antisymm (by exact_mod_cast he) (support_pos hd)
  · rintro rfl
    exact one_mem le_rfl

theorem weight_nonneg (k r : ℝ) (hc : 0 ≤ c) (d : ℕ) : 0 ≤ weight k c r d := by
  unfold weight kernel
  positivity

theorem weight_pos (k : ℝ) (hc : 0 ≤ c) (hd : d ∈ support r) : 0 < weight k c r d := by
  have ht : 0 < (d.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr (support_pos hd)
  unfold weight kernel
  positivity

theorem weight_mono (hk : 0 ≤ k) (hc : 0 ≤ c) (hrs : r ≤ s) (d : ℕ) :
    weight k c r d ≤ weight k c s d := by
  unfold weight kernel
  refine mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity) ?_) (by positivity)
  gcongr

theorem weight_anti (k r : ℝ) (hc : 0 ≤ c) (h : c ≤ c') (d : ℕ) :
    weight k c' r d ≤ weight k c r d := by
  unfold weight kernel
  refine mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity) ?_) (by positivity)
  gcongr

theorem F_neg (k c : ℝ) (hr : r < 0) : F k c r = 0 := by
  simp [F,Gram.G,support_neg hr]

theorem F_zero (k c : ℝ) : F k c 0 = 1/(1+c) := by
  simp [F,Gram.G,support_zero,weight,kernel]

theorem F_mono (hk : 0 ≤ k) (hc : 0 ≤ c) : Monotone (F k c) := by
  intro r s hrs
  exact (sum_le_sum (s:=support r) (fun d _ => weight_mono hk hc hrs d)).trans
    (sum_le_sum_of_subset_of_nonneg (support_mono hrs) (fun d _ _ => weight_nonneg _ _ hc d))

theorem F_anti (k r : ℝ) (hc : 0 ≤ c) (h : c ≤ c') : F k c' r ≤ F k c r :=
  sum_le_sum (s:=support r) fun d _ => weight_anti k r hc h d

theorem F_nonneg (k r : ℝ) (hc : 0 ≤ c) : 0 ≤ F k c r :=
  sum_nonneg (s:=support r) fun d _ => weight_nonneg k r hc d

theorem F_pos (k : ℝ) (hc : 0 ≤ c) (hr : 0 ≤ r) : 0 < F k c r :=
  sum_pos (fun _ hd => weight_pos k hc hd) ⟨1,one_mem hr⟩

theorem gram_data (k : ℝ) (hc : 0 ≤ c) (hr : 0 ≤ r) {Q : Finset ℕ}
    (hq : ∀ q ∈ Q, Nat.Prime q) : Gram.Data (support r) Q (weight k c r) :=
  ⟨one_mem hr,fun _ hd => weight_pos k hc hd,hq⟩

theorem weight_cubic (hd : 0 < d) (c r : ℝ) :
    weight 3 c r d = 1 / ((d.totient:ℝ) * (1+c*((d:ℝ)/exp r)^3)) := by
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  have he : exp (3*(log d-r)) = ((d:ℝ)/exp r)^3 := by
    rw [show (3:ℝ) = ↑(3:ℕ) by norm_num, exp_nat_mul, exp_sub, exp_log hd']
  rw [weight,kernel,he,one_div,one_div,one_div,mul_inv]

theorem weight_half (hd : 0 < d) (c r : ℝ) :
    weight (1/2) c r d = 1 / ((d.totient:ℝ) * (1+c*Real.sqrt ((d:ℝ)/exp r))) := by
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  rw [weight,kernel,show 1/2*(log d-r) = (log d-r)/2 by ring, exp_half, exp_sub,exp_log hd',
    one_div,one_div,one_div,mul_inv]

theorem obj_cubic (c r : ℝ) (y : ℕ → ℝ) :
    Gram.obj (support r) (weight 3 c r) y = localNorm (exp r) c (support r) y := by
  refine sum_congr rfl fun d hd => ?_
  rw [weight_cubic (support_pos hd),one_div,div_inv_eq_mul]
  ring

theorem obj_half (c r : ℝ) (y : ℕ → ℝ) :
    Gram.obj (support r) (weight (1/2) c r) y = halfNorm (exp r) c (support r) y := by
  refine sum_congr rfl fun d hd => ?_
  rw [weight_half (support_pos hd),one_div,div_inv_eq_mul]
  ring

theorem obj_plain (k r : ℝ) (y : ℕ → ℝ) :
    Gram.obj (support r) (weight k 0 r) y = sqNorm (support r) y := by
  exact sum_congr rfl fun d _ => by simp [weight,kernel,div_inv_eq_mul,mul_comm]

end Ptwo.Full
