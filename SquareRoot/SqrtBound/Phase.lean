import SqrtBound.InnerSpacing

/-! Separation of the phase of an exact correlation. -/
noncomputable section
open Finset
open scoped ComplexConjugate
namespace RootSieve.Frame

variable (s : Frame) {q k l c : ℕ}
def freq (q : ℕ) : ℝ := 2*q * Real.sqrt (s.x*s.L / (s.C*s.K))

lemma freq_pos (hq : 1 ≤ q) : 0 < s.freq q := by
  have := s.xPos
  have := s.Cpos
  have := s.Kpos
  have := s.Lpos
  unfold freq
  positivity

lemma freq_sq (q : ℕ) : (s.freq q)^2 = 4 * (q:ℝ)^2 * (s.x*s.L/(s.C*s.K)) := by
  have := s.xPos
  have := s.Lpos
  have := s.Cpos
  unfold freq
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  ring

lemma freq_range (hq : 1 ≤ q) :
    s.F*q/s.K ≤ s.freq q ∧ s.freq q ≤ 4*s.F*q/s.K := by
  have hF := s.Fpos
  have hT := s.Tpos
  have hK := s.Kpos
  have hM := s.Mpos
  have hC := s.Cpos
  have he : s.freq q ^ 2 = 4*s.x/s.T^2*(s.F*q/s.K)^2 := by
    rw [s.freq_sq, s.L_eq, s.F_eq]
    field_simp
  have hp : 1 ≤ 4*s.x/s.T^2 := by
    rw [le_div_iff₀ (by positivity)]
    linarith only [s.xlo,s.xPos]
  have hp' : 4*s.x/s.T^2 ≤ 16 := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [s.xhi,s.xPos]
  constructor
  · rw [← sq_le_sq₀ (by positivity) (s.freq_pos hq).le, he]
    exact le_mul_of_one_le_left (sq_nonneg _) hp
  · rw [← sq_le_sq₀ (s.freq_pos hq).le (by positivity), he]
    exact (mul_le_mul_of_nonneg_right hp' (sq_nonneg _)).trans_eq (by ring)

lemma freq_one (hq : 1 ≤ q) : 1 ≤ s.freq q := by
  have hq' : 1 ≤ (q:ℝ) := by exact_mod_cast hq
  apply le_trans _ (s.freq_range hq).1
  rw [le_div_iff₀ s.Kpos,one_mul]
  exact s.FK.trans (le_mul_of_one_le_right s.Fpos.le hq')

private lemma prod_eq {u : Triple} (hu : valid s.N s.D u) (hq : 1 ≤ q) (l : ℕ) :
    s.freq q * s.y (u,l) * Real.sqrt s.K =
      2*Real.sqrt (s.x*l/den u) * q := by
  have hC := s.Cpos
  have hL := s.Lpos
  have hK := s.Kpos
  have hx := s.xPos
  have hY : 0 ≤ s.y (u,l) := Real.sqrt_nonneg _
  have hB := s.freq_pos hq
  have hc : 0 < (den u:ℝ) := by exact_mod_cast (s.pos_triple hu).2.2.2
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow,mul_pow,s.freq_sq,s.y_sq,Real.sq_sqrt hK.le,mul_pow,mul_pow,
    Real.sq_sqrt (by positivity)]
  dsimp only
  field_simp
  ring

private lemma diff_eq {u : Triple} (hu : valid s.N s.D u) (hq : 1 ≤ q) (l k : ℕ) :
    radPhase s.x (den u) (k+q) l - radPhase s.x (den u) k l =
     s.freq q * s.y (u,l) * s.g q k := by
  have hx := s.xPos
  have hr : 0 < rootSum q k := by unfold rootSum; positivity
  have hroot (j : ℕ) : radPhase s.x (den u) j l =
      2*Real.sqrt (s.x*l/den u)*Real.sqrt j := by
    unfold radPhase
    rw [show s.x*j*l/den u = (s.x*l/den u)*j by ring,Real.sqrt_mul (by positivity)]
    ring
  have he : (Real.sqrt ↑(k+q) - Real.sqrt (k:ℝ))*rootSum q k = (q:ℝ) := by
    unfold rootSum
    rw [mul_comm, ← sq_sub_sq,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
    push_cast
    ring
  rw [hroot,hroot,g, ← mul_div_assoc,s.prod_eq hu hq, ← mul_sub,eq_div_iff hr.ne',
    mul_assoc,he]

def corrCoef (a : ℕ → ℂ) (q k : ℕ) := a (k+q) * conj (a k)
lemma corrCoef_unit {a : ℕ → ℂ} (ha : UnitCoeffs a) (q k : ℕ) :
    ‖corrCoef a q k‖ ≤ 1 := by
  rw [corrCoef,norm_mul,Complex.norm_conj]
  simpa using mul_le_mul (ha (k+q)) (ha k) (norm_nonneg _) zero_le_one

lemma corr_eq {u : Triple} (hu : valid s.N s.D u) (hq : 1 ≤ q) (l : ℕ)
    (a : ℕ → ℂ) (I : Finset ℕ) :
    corr I (twistRoot s.x (den u) l a) q = ∑ k ∈ overlap I q,
      corrCoef a q k * wave (s.freq q * s.y (u,l) * s.g q k) := by
  refine sum_congr rfl fun k _ => ?_
  rw [← s.diff_eq hu hq, wave_sub, twistRoot, twistRoot, map_mul,corrCoef]
  ring

end RootSieve.Frame
