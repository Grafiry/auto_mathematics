import Ptwo.MBarrier

/-! Propagate the simultaneous residuals of the two delayed equations.
The constant in this bound is independent of the prime cells. -/
noncomputable section
open Set
namespace Ptwo.MTable
def err (j : ℝ → ℝ) (i : ℕ) (t : ℝ) :=
  2^58*moment j (((i:ℝ)+t)/512) - P i t

variable {ρ : ℝ → ℝ} (h : Dickman ρ) {i : ℕ}
include h
lemma j_error (hi : i < 4096) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) {n : ℕ} (hn : n ≤ i) :
    |2^58*cumulative ρ (((i:ℝ)+t)/512-n/512) -
        DickTable.poly (DickTable.raw (i-n)) t| ≤ ((i:ℝ)+t)^2 := by
  have hh := DickTable.uniform_error h (i := i-n) (by omega) t ht
  have he : (((i-n:ℕ):ℝ)+t)/512 = ((i:ℝ)+t)/512-n/512 := by rw [Nat.cast_sub hn];ring
  rw [DickTable.err,he,one_mul] at hh
  have hp := ht.1
  apply hh.trans
  gcongr
  exact Nat.sub_le _ _

lemma lag_j (hi : i < 4096) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    |2^58*cumulative ρ (((i:ℝ)+t)/512-1)-p (delayedD i) t| ≤ ((i:ℝ)+t)^2 := by
  rw [delayedD_eq]
  split
  · rename_i hx
    have hh : (i:ℝ) ≤ 511 := by exact_mod_cast (show i ≤ 511 by omega)
    rw [Dickman.jneg (by linarith [ht.2]),mul_zero,sub_zero,abs_zero]
    positivity
  · rename_i hx
    simpa using (j_error h hi ht (not_lt.mp hx))

lemma err_diff (hi : 32 ≤ i) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (err (cumulative ρ) i)
      (2^58*Moment.rhs (cumulative ρ) (((i:ℝ)+t)/512)/((i:ℝ)+t)-Pd i t) t := by
  have hi' : 32 ≤ (i:ℝ) := by exact_mod_cast hi
  have h₀ : 1/16 < ((i:ℝ)+t)/512 := by linarith [ht.1]
  have h₁ : ((i:ℝ)+t)/512 ≠ 1 := by
    rcases lt_or_ge i 512 with h'|h'
    · have hh : (i:ℝ) ≤ 511 := by exact_mod_cast (show i ≤ 511 by omega)
      linarith [ht.2]
    · have hh : (512:ℝ) ≤ i := by exact_mod_cast h'
      linarith [ht.1]
  have hc := (Moment.ode h h₀ h₁).comp t
    (((hasDerivAt_id' t).const_add (i:ℝ)).div_const 512)
  have hp : 0 < (i:ℝ)+t := by linarith [ht.1]
  have eq (z : ℝ) : (2:ℝ)^58*z/((i:ℝ)+t) =
      2^58*(z/(((i:ℝ)+t)/512)*(1/512)) := by field_simp
  rw [eq]
  exact (hc.const_mul (2^58:ℝ)).sub (dP i t)

lemma err_bound (hi' : i < 4096) :
    ∀ t ∈ Icc (0:ℝ) 1, |err (cumulative ρ) i t| ≤ barrier ((i:ℝ)+t) := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro t ht
    by_cases hi : i < 32
    · have hl : (i:ℝ) ≤ 31 := by exact_mod_cast (show i ≤ 31 by omega)
      have hn := ht.1
      rw [err,base hi, Moment.zero h.profile (by linarith [ht.2]),mul_zero,sub_zero,abs_zero]
      unfold barrier
      positivity
    have hi := not_lt.mp hi
    have hs : 32 ≤ (i:ℝ) := by exact_mod_cast hi
    obtain ⟨hm,hp⟩ := step hi hi'
    have hcont : Continuous (err (cumulative ρ) i) :=
      (continuous_const.mul ((Moment.cont h.profile).comp (by fun_prop))).sub
        (continuous_iff_continuousAt.mpr (fun v => (dP i v).continuousAt))
    apply bound_on_cell (a := (i:ℝ)) (by linarith) hcont _ _ ht
    · intro u hu
      have hu' : u ∈ Icc (0:ℝ) 1 := ⟨hu.1.le,hu.2.le⟩
      have hχ : 32 ≤ (i:ℝ)+u := by linarith [hu.1]
      have hn : (0:ℝ) < i+u := by linarith
      refine ⟨_,err_diff h hi hu,?_⟩
      let x := ((i:ℝ)+u)/512
      let j := cumulative ρ
      have hj := lag_j h hi' hu'
      have hJ := j_error h hi' hu' hi
      rw [show ((32:ℕ):ℝ)/512 = 1/16 by norm_num] at hJ
      have hlag :
          |2^58*moment j (x-1) - p (delayedM i) u| ≤
            if 512 ≤ (i:ℝ)+u then barrier ((i:ℝ)+u) else 0 := by
        rw [delayedM_eq]
        by_cases h₅ : i < 512
        · have hl : (i:ℝ) ≤ 511 := by exact_mod_cast (show i ≤ 511 by omega)
          have ht₀ : (i:ℝ)+u < 512 := by linarith [hu.2]
          rw [ite_eq_left h₅, ite_eq_right (not_le.mpr ht₀),
            Moment.zero h.profile (by unfold x; linarith),mul_zero,sub_zero,abs_zero]
        · have hl : 512 ≤ (i:ℝ) := by exact_mod_cast (not_lt.mp h₅)
          have ht₀ : 512 ≤ (i:ℝ)+u := by linarith [hu.1]
          rw [ite_eq_right h₅,ite_eq_left ht₀]
          have hh := ih (i-512) (by omega) (by omega) u hu'
          rw [err,show (((i-512:ℕ):ℝ)+u)/512 = x-1 by
            unfold x; rw [Nat.cast_sub (not_lt.mp h₅)]; norm_num;ring] at hh
          apply hh.trans
          exact barrier_mono (mem_Ici.mpr (add_nonneg (Nat.cast_nonneg (i-512)) hu.1.le))
            (mem_Ici.mpr hn.le) (by gcongr; exact Nat.sub_le _ _)
      have ht₁ := hp u hu'
      have hgoal := barrier_slack hχ
      rw [mul_sub, mul_div_cancel₀ _ hn.ne',err, Moment.rhs]
      unfold x j at hlag
      rw [abs_le] at hj hJ hlag ht₁ ⊢
      constructor <;> linarith only [hj.1,hj.2,hJ.1,hJ.2,hlag.1,hlag.2,ht₁.1,ht₁.2,
        hgoal,sq_nonneg ((i:ℝ)+u)]
    · have h₀ := ih (i-1) (by omega) (by omega) 1 (by simp)
      have hc : (((i-1:ℕ):ℝ)+1) = i := by rw [Nat.cast_sub (by omega),Nat.cast_one];ring
      rw [err,hc] at h₀
      rw [err,hm,add_zero]
      exact h₀

theorem enclosure (hi : i < 4096) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    |moment (cumulative ρ) (((i:ℝ)+t)/512) - P i t / 2^58| ≤ 0.000011 := by
  have ht' : (i:ℝ)+t ≤ 4096 := by
    have : (i:ℝ) ≤ 4095 := by exact_mod_cast (show i ≤ 4095 by omega)
    linarith [ht.2]
  have h₁ := (err_bound h hi t ht).trans
    (barrier_mono (mem_Ici.mpr (by have := ht.1; positivity)) (mem_Ici.mpr (by norm_num)) ht')
  rw [err,barrier,abs_sub_le_iff] at h₁
  rw [abs_sub_le_iff]
  constructor <;> linarith only [h₁.1,h₁.2]
end Ptwo.MTable
