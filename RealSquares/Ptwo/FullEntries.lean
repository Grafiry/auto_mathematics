import Ptwo.FullShift

/-! Public comparisons for the one-prime and two-prime Gram entries. -/

noncomputable section
open Real Finset
namespace Ptwo.Full

variable {q v : ℕ} {k c r : ℝ}

theorem partial_true (k c r : ℝ) : partialF (fun _ => True) k c r = F k c r := by
  simp [partialF,restrict,F,Gram.G]

theorem J_eq (k c r : ℝ) (q : ℕ) :
    J k c r q = q * partialF (withQ (fun _ => True) q) k c r := by
  simp [J,Gram.J,partialF,restrict,withQ,sum_filter]

theorem J_filter (k c r : ℝ) (q : ℕ) :
    J k c r q = q * partialF (fun d => q ∣ d) k c r := by
  simp [J,Gram.J,partialF,restrict,sum_filter]
  exact Or.inl (sum_congr rfl fun d _ => by by_cases h : q ∣ d <;> simp [h])

theorem J_lower (hk : 0 ≤ k) (hc : 0 ≤ c) (hp : q.Prime) (r : ℝ) :
    F k c (r-log q) ≤ J k c r q := by
  rw [← partial_true, J_eq]
  exact restricted_lower hk hc hp (fun _ => Iff.rfl) r

theorem J_le_F (hk : 0 ≤ k) (hc : 0 ≤ c) (hp : q.Prime) (r : ℝ) :
    J k c r q ≤ F k c r := by
  rw [← partial_true, J_eq]
  exact restricted_upper hk hc hp (fun _ => Iff.rfl) r

theorem J_upper (hk : 0 ≤ k) (hc : 0 ≤ c) (hp : q.Prime) (r : ℝ) :
    J k c r q ≤ F k c (r-log q) + (F k c (r-log q) - F k c (r-2*log q))/((q:ℝ)-1) := by
  rw [← partial_true, ← partial_true k c (r-2*log q), J_eq]
  exact restricted_refined hk hc hp (fun _ => Iff.rfl) r

theorem J_bounds (hk : 0 ≤ k) (hc : 0 ≤ c) (hp : q.Prime) (r : ℝ) :
    F k c (r-log q) ≤ J k c r q ∧
    J k c r q ≤ min (F k c r)
      (F k c (r-log q) + (F k c (r-log q) - F k c (r-2*log q))/((q:ℝ)-1)) :=
  ⟨J_lower hk hc hp r,le_min (J_le_F hk hc hp r) (J_upper hk hc hp r)⟩

theorem J_nonneg (k r : ℝ) (hc : 0 ≤ c) (q : ℕ) : 0 ≤ J k c r q := by
  unfold J Gram.J
  exact mul_nonneg (Nat.cast_nonneg _)
    (sum_nonneg fun d _ => weight_nonneg k r hc d)

theorem J_pos (hk : 0 ≤ k) (hc : 0 ≤ c) (hp : q.Prime) (hr : log q ≤ r) :
    0 < J k c r q := (F_pos k hc (sub_nonneg.mpr hr)).trans_le (J_lower hk hc hp r)

theorem J_zero (hp : q.Prime) (hr : r < log q) (k c : ℝ) : J k c r q = 0 := by
  have hh : exp r < (q:ℝ) := (lt_log_iff_exp_lt (by exact_mod_cast hp.pos)).mp hr
  have he : (support r).filter (fun d => q ∣ d) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro d hd
    obtain ⟨hd,hqd⟩ := mem_filter.mp hd
    exact (not_le.mpr hh) ((Nat.cast_le.mpr (Nat.le_of_dvd (support_pos hd) hqd)).trans
      (mem_support.mp hd).2)
  rw [J,Gram.J,he,sum_empty,mul_zero]

theorem Hpair_lower (hk : 0 ≤ k) (hc : 0 ≤ c) (hq : q.Prime) (hv : v.Prime)
    (hne : q ≠ v) (r : ℝ) :
    F k c (r-log q-log v) ≤ Hpair k c r q v := by
  have hcop := (Nat.coprime_primes hv hq).mpr hne.symm
  have hs : Stable (fun d => v ∣ d) q := fun _ => hcop.dvd_mul_left
  refine (J_lower hk hc hv (r-log q)).trans ?_
  rw [J_filter]
  refine (mul_le_mul_of_nonneg_left (restricted_lower hk hc hq hs r)
    (Nat.cast_nonneg v)).trans_eq ?_
  rw [← mul_assoc,mul_comm (v:ℝ),Hpair,Gram.Hpair]
  congr 1
  unfold partialF restrict
  refine sum_congr ?_ fun _ _ => rfl
  ext d
  simp only [mem_filter, withQ]
  exact and_congr_right' ⟨fun h => (Nat.coprime_primes hq hv |>.mpr hne).mul_dvd_of_dvd_of_dvd
    h.2 h.1, fun h => ⟨(dvd_mul_left v q).trans h,(dvd_mul_right q v).trans h⟩⟩

end Ptwo.Full
