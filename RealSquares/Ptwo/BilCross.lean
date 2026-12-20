import Ptwo.BilSpacing
import Ptwo.BilAbel

/-! Diagonal and off-diagonal bounds in the finite mean square. -/
noncomputable section
open Finset Real
open scoped BigOperators ComplexConjugate
namespace Ptwo.Bil
open Trig

def sample (P : ℝ) := Icc ⌈P⌉₊ ⌊2*P⌋₊

def atom (x P : ℝ) (i : Freq) (n : ℕ) : ℂ :=
  (amp P (size x P i) n:ℂ) * wave (X x*ratio i/n)

def mix (x P : ℝ) (i j : Freq) : ℂ :=
  ∑ n ∈ sample P, atom x P i n * conj (atom x P j n)

def scaleA (x P : ℝ) := Real.sqrt (H x)/P
def scaleB (x P R : ℝ) := R^2*Real.sqrt P/H x

def offBound (x P R : ℝ) (i j : Freq) : ℝ :=
  scaleA x P * (Real.sqrt (size x P i) + Real.sqrt (size x P j)) + scaleB x P R

variable {R x P : ℝ} {S : Finset ℕ} {N : ℕ} {i j : Freq}

lemma sample_loc (hp : 1 ≤ P) {n : ℕ} (hn : n ∈ sample P) : Located P n :=
  located_interval (Nat.le_ceil P) (Nat.floor_le (by linarith : 0 ≤ 2*P)) hn

lemma sample_card (hp : 1 ≤ P) : ((sample P).card:ℝ) ≤ P+1 :=
  dyadic_card hp (Nat.le_ceil P) (Nat.floor_le (by linarith))

lemma off_nonneg (hx : 1 ≤ x) (hp : 1 ≤ P) (R : ℝ) (i j : Freq) :
    0 ≤ offBound x P R i j := by
  have hh := H_pos hx
  have hp0 := zero_lt_one.trans_le hp
  unfold offBound scaleA scaleB
  positivity

theorem mix_self (hx : 1 ≤ x) (hp : 1 ≤ P) (hi : Good R i) :
    ‖mix x P i i‖ ≤ (P+1) * V (size x P i)^2 := by
  have ht := hi.spos hx (zero_lt_one.trans_le hp)
  calc
    _ ≤ ∑ _n ∈ sample P, V (size x P i)^2 := by
      apply norm_sum_le_of_le
      intro n hn
      rw [norm_mul,RCLike.norm_conj,← sq]
      apply pow_le_pow_left₀ (norm_nonneg _)
      rw [atom,norm_mul,Complex.norm_real,Real.norm_eq_abs,norm_wave,mul_one]
      exact amp_bound hp ht (sample_loc hp hn)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (sample_card hp) (sq_nonneg _)

private lemma mix_eq (x P : ℝ) (i j : Freq) :
    mix x P i j = ∑ n ∈ sample P,
      ((amp P (size x P i) n * amp P (size x P j) n : ℝ):ℂ) * wave (gapPhase x i j/n) := by
  apply sum_congr rfl
  intro n _
  rw [atom,atom,map_mul,Complex.conj_ofReal,Complex.ofReal_mul,
    show gapPhase x i j/n = X x*ratio i/n-X x*ratio j/n by unfold gapPhase;ring,
    wave_sub]
  ring

theorem mix_other (hx : 1 ≤ x) (hp : 1 ≤ P) (hr : 0 < R)
    (hi : Good R i) (hj : Good R j) (hne : i ≠ j) :
    ‖mix x P i j‖ ≤ P * 320 * (V (size x P i)*V (size x P j)) * offBound x P R i j := by
  have hp0 := zero_lt_one.trans_le hp
  have hu := phase_sqrt_upper hx hp0 hi hj
  have hl := phase_sqrt_lower hx hp0 hr hi hj hne
  have hab := abel_bound hp (hi.spos hx hp0) (hj.spos hx hp0) (phase_ne hx hr hi hj hne)
    (Nat.le_ceil P) (Nat.floor_le (by linarith : 0 ≤ 2*P))
  rw [mix_eq]
  refine hab.trans ?_
  let A := Real.sqrt (H x) * (Real.sqrt (size x P i) + Real.sqrt (size x P j))
  let B := P*scaleB x P R
  let Z := Real.sqrt (|gapPhase x i j|/P)
  have hA : 0 ≤ A := by unfold A; positivity
  have hh := H_pos hx
  have hB : 0 ≤ B := by unfold B scaleB; positivity
  have hu' : Z ≤ 4/3*A := by unfold A Z; rw [← mul_assoc]; exact hu
  have hl' : P/Z ≤ B := by
    rw [show P/Z = P*(1/Z) by ring]
    exact mul_le_mul_of_nonneg_left hl hp0.le
  have h : 238*(Z+P/Z) ≤ 320*(A+B) := by linarith
  have he : P*offBound x P R i j = A+B := by
    unfold offBound scaleA A B
    field_simp
  have ht := mul_nonneg (V_nonneg (size x P i)) (V_nonneg (size x P j))
  refine le_trans (le_of_eq (by ring)) ((mul_le_mul_of_nonneg_right h ht).trans_eq ?_)
  rw [← he]; ring

/-- Expand a finite mean square before taking absolute values. -/
theorem cauchy_gram {ι : Type*} (A : Finset ι) (I : Finset ℕ)
    (b : ι → ℝ) (z : ι → ℕ → ℂ) :
    ∑ n ∈ I, ‖∑ i ∈ A, (b i:ℂ)*z i n‖^2 ≤
      ∑ i ∈ A, ∑ j ∈ A, |b i| * |b j| * ‖∑ n ∈ I, z i n * conj (z j n)‖ := by
  have he : ((∑ n ∈ I, ‖∑ i ∈ A, (b i:ℂ)*z i n‖^2 : ℝ):ℂ) =
      ∑ i ∈ A, ∑ j ∈ A, (b i:ℂ) * (b j:ℂ) * ∑ n ∈ I, z i n * conj (z j n) := by
    simp only [Complex.ofReal_sum,Complex.ofReal_pow,← Complex.mul_conj',map_sum,map_mul,
      Complex.conj_ofReal,sum_mul,mul_sum]
    conv_rhs => rw [sum_comm]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    apply sum_congr rfl
    intro n _
    ring
  rw [← Complex.norm_of_nonneg (sum_nonneg (s:=I)
    (f:=fun n ↦ ‖∑ i ∈ A, (b i:ℂ)*z i n‖^2) (fun _ _ ↦ sq_nonneg _)),he]
  apply norm_sum_le_of_le
  intro i _
  apply norm_sum_le_of_le
  intro j _
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,le_refl]

def magnitude (x P : ℝ) (b : Freq → ℝ) (i : Freq) := |b i| * V (size x P i)

lemma mix_weighted (hx : 1 ≤ x) (hp : 1 ≤ P) (hr : 0 < R)
    (hi : Good R i) (hj : Good R j) (b : Freq → ℝ) :
    |b i| * |b j| * ‖mix x P i j‖ ≤
    (if i = j then (P+1)*magnitude x P b i^2 else 0) +
      P*320*magnitude x P b i*magnitude x P b j*offBound x P R i j := by
  by_cases he : i = j
  · subst j
    rw [ite_eq_left rfl]
    have hv := V_nonneg (size x P i)
    have hp0 := zero_lt_one.trans_le hp
    have hf := off_nonneg hx hp R i i
    unfold magnitude
    refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
    exact (mul_le_mul_of_nonneg_left (mix_self hx hp hi)
      (by positivity : 0 ≤ |b i| * |b i|)).trans_eq (by ring)
  · rw [ite_eq_right he,zero_add]
    exact (mul_le_mul_of_nonneg_left (mix_other hx hp hr hi hj he)
      (by positivity : 0 ≤ |b i| * |b j|)).trans_eq (by unfold magnitude; ring)

end Ptwo.Bil
