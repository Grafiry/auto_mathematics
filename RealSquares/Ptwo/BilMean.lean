import Ptwo.BilFinite

/-! The finite mean square, normalized to match the two terms of the
bilinear error. -/
noncomputable section
open Finset Real
open scoped BigOperators
namespace Ptwo.Bil
open Trig

def poly (S : Finset ℕ) (y : ℕ → ℝ) (x P : ℝ) (N n : ℕ) : ℂ :=
  ∑ i ∈ frequencies S N, (bval S y i:ℂ) * atom x P i n

def mainScale (x P R K : ℝ) : ℝ := 8 * R^2 * K / (H x/P)^2
def otherScale (x P R : ℝ) : ℝ :=
  100000 * (energyFactor x P R)^2 * (scaleA x P + scaleB x P R)
def meanScale (x P R K : ℝ) : ℝ := mainScale x P R K + otherScale x P R

lemma scale_nonneg {x P R K : ℝ} (hx : 1 ≤ x) (hp : 0 < P) (hk : 0 < K) :
    0 ≤ meanScale x P R K := by
  have hh := H_pos hx
  unfold meanScale mainScale otherScale energyFactor scaleA scaleB
  positivity

lemma off_sum_identity (I : Finset Freq) (g : Freq → ℝ) (x P R : ℝ) :
    (∑ i ∈ I, ∑ j ∈ I, P*320*g i*g j*offBound x P R i j) =
      P*320 * (2 * scaleA x P * (∑ i ∈ I, g i) *
          (∑ i ∈ I, g i*Real.sqrt (size x P i)) +
        scaleB x P R * (∑ i ∈ I, g i)^2) := by
  have he : ∀ i j, P*320*g i*g j*offBound x P R i j =
      (P*320*scaleA x P)*(g i*Real.sqrt (size x P i))*g j +
      (P*320*scaleA x P)*g i*(g j*Real.sqrt (size x P j)) +
      (P*320*scaleB x P R)*g i*g j := fun _ _ ↦ by unfold offBound; ring
  simp only [he,sum_add_distrib,← mul_sum,← sum_mul]
  ring

variable {x P R K : ℝ} {S : Finset ℕ}

lemma off_sum_bound (hx : 1 ≤ x) (hp : 0 < P) (hr : 0 < R)
    (hS : Support S R) (y : ℕ → ℝ) (N : ℕ) :
    (∑ i ∈ frequencies S N, ∑ j ∈ frequencies S N,
      P*320*magnitude x P (bval S y) i*magnitude x P (bval S y) j*offBound x P R i j)
    ≤ P * otherScale x P R * halfNorm R S y^2 := by
  let I := frequencies S N
  let g := magnitude x P (bval S y)
  let L := ∑ i ∈ I, g i
  let T := ∑ i ∈ I, g i*Real.sqrt (size x P i)
  let Z := energyFactor x P R * halfNorm R S y
  have hL : 0 ≤ L := sum_nonneg fun i _ ↦ mul_nonneg (abs_nonneg _) (V_nonneg _)
  have hT : 0 ≤ T := sum_nonneg fun i _ ↦ mul_nonneg
    (mul_nonneg (abs_nonneg _) (V_nonneg _)) (Real.sqrt_nonneg _)
  have hL' : L ≤ 8*Z := mag_sum hx hp hr hS y N
  have hT' : T ≤ 17*Z := mag_sqrt_sum hx hp hr hS y N
  have hZ : 0 ≤ Z := mul_nonneg (div_nonneg (sq_nonneg _) (div_pos (H_pos hx) hp).le)
    (halfNorm_nonneg _ _ _)
  have hh := H_pos hx
  have ha : 0 ≤ scaleA x P := by unfold scaleA;positivity
  have hb : 0 ≤ scaleB x P R := by unfold scaleB;positivity
  rw [off_sum_identity]
  change P*320*(2*scaleA x P*L*T+scaleB x P R*L^2) ≤ _
  calc
    _ ≤ P*320*(2*scaleA x P*(8*Z)*(17*Z) + scaleB x P R*(8*Z)^2) := by gcongr
    _ = P*(87040*scaleA x P + 20480*scaleB x P R)*Z^2 := by ring
    _ ≤ P*(100000*scaleA x P + 100000*scaleB x P R)*Z^2 := by gcongr <;> norm_num
    _ = _ := by unfold otherScale Z; ring

lemma diag_sum_bound (hx : 1 ≤ x) (hp : 7 ≤ P) (hr : 0 < R) (hk : 0 < K)
    (hS : Support S R) (hK : KBound R K) (y : ℕ → ℝ) (N : ℕ) :
    (∑ i ∈ frequencies S N, ∑ j ∈ frequencies S N, if i = j then
      (P+1)*magnitude x P (bval S y) i^2 else 0)
    ≤ P * mainScale x P R K * halfNorm R S y^2 := by
  have hp0 : 0 < P := by linarith
  have hh := H_pos hx
  have hnorm := halfNorm_nonneg R S y
  calc
    _ = (P+1) * ∑ i ∈ frequencies S N, magnitude x P (bval S y) i ^ 2 := by
      rw [mul_sum]
      apply sum_congr rfl
      intro i hi
      simp [hi]
    _ ≤ (P+1) * (7/(H x/P)^2 * (R^2 * K * halfNorm R S y^2)) :=
      mul_le_mul_of_nonneg_left (mag_second_sum hx hp0 hr hS hK y N) (by positivity)
    _ = ((P+1)*7) * (R^2*K*halfNorm R S y^2/(H x/P)^2) := by ring
    _ ≤ P*8 * (R^2*K*halfNorm R S y^2/(H x/P)^2) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = _ := by unfold mainScale;ring

theorem finite_mean (hx : 1 ≤ x) (hp : 7 ≤ P) (hr : 0 < R) (hk : 0 < K)
    (hS : Support S R) (hK : KBound R K) (y : ℕ → ℝ) (N : ℕ) :
    (∑ n ∈ sample P, ‖poly S y x P N n‖^2) ≤
      P * meanScale x P R K * halfNorm R S y^2 := by
  have hp1 : 1 ≤ P := by linarith
  refine (cauchy_gram (frequencies S N) (sample P) (bval S y) (atom x P)).trans ?_
  have hu := sum_le_sum (s := frequencies S N) (fun i hi ↦
    sum_le_sum (s := frequencies S N) (fun j hj ↦
      mix_weighted hx hp1 hr (good_of_mem hS hi) (good_of_mem hS hj) (bval S y)))
  refine hu.trans ?_
  simp only [sum_add_distrib]
  exact (add_le_add (diag_sum_bound hx hp hr hk hS hK y N)
    (off_sum_bound hx (by linarith) hr hS y N)).trans_eq (by unfold meanScale;ring)

end Ptwo.Bil
