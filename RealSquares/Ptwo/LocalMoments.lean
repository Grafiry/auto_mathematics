import Ptwo.LocalProduct

/-! Three exact or one-sided moments of the denominator multiplicities. -/
noncomputable section
open Finset
open scoped BigOperators
namespace Ptwo.Local
open Trig

def factor (p : ℕ) : ℝ := 1 + 1/(p:ℝ) + 1/(p:ℝ)^2
def row (d f : ℕ) : ℝ :=
  euler (fun p ↦ if p ∣ f then 1/(p:ℝ)^2 else factor p) d

lemma row_nonneg (d f : ℕ) : 0 ≤ row d f := by
  unfold row euler
  apply prod_nonneg
  intro p _
  unfold factor
  split <;> positivity

def cube (p : ℕ) := (p:ℝ)^3-1

lemma euler_cube {k : ℕ} (hk : Squarefree k) :
    euler cube k = (k:ℝ)^3*density k := by
  have h : ∀ p ∈ k.primeFactors, cube p = (p:ℝ)^3*(1-1/(p:ℝ)^3) := by
    intro p hp
    have h0 := (Nat.mem_primeFactors.mp hp).1.pos
    unfold cube
    field_simp
  unfold euler
  rw [prod_congr rfl h,prod_mul_distrib,prod_pow]
  rw [show (∏ p ∈ k.primeFactors, (p:ℝ)) = (k:ℝ) from euler_id hk]
  rfl

lemma euler_cube_pos (k : ℕ) : 0 ≤ euler cube k := by
  unfold euler cube
  apply prod_nonneg
  intro p hp
  exact sub_nonneg.mpr (one_le_pow₀ (by exact_mod_cast (Nat.mem_primeFactors.mp hp).1.one_le))

lemma euler_cube_le {k : ℕ} (hk : Squarefree k) : euler cube k ≤ (k:ℝ)^3 := by
  rw [← euler_id hk]
  unfold euler cube
  rw [← prod_pow]
  apply prod_le_prod
  · intro p hp
    exact sub_nonneg.mpr (one_le_pow₀ (by exact_mod_cast (Nat.mem_primeFactors.mp hp).1.one_le))
  · intro p _
    linarith

private lemma cube_bad {k : ℕ} (hk : Squarefree k) :
    euler (fun p ↦ ((p:ℝ)-2)*cube p + ((p:ℝ)-1)) k ≤
      k.totient * (k:ℝ)^3 := by
  rw [← euler_phi hk,← euler_id hk]
  unfold euler cube
  rw [← prod_pow, ← prod_mul_distrib]
  apply prod_le_prod
  · intro p hp
    have h : (2:ℝ) ≤ p := by exact_mod_cast (Nat.mem_primeFactors.mp hp).1.two_le
    have h1 : (1:ℝ) ≤ (p:ℝ)^3 := one_le_pow₀ (by linarith)
    exact add_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  · intro p hp
    have h : (1:ℝ) ≤ p := by exact_mod_cast (Nat.mem_primeFactors.mp hp).1.one_le
    have h1 := le_self_pow₀ h (by norm_num : 3 ≠ 0)
    linarith

private lemma cube_good {k : ℕ} (hk : Squarefree k) :
    euler cube k = (k:ℝ)^2 * k.totient * euler factor k := by
  rw [← euler_phi hk,← euler_id hk]
  unfold euler cube factor
  rw [← prod_pow,← prod_mul_distrib,← prod_mul_distrib]
  apply prod_congr rfl
  intro p hp
  have h : 0 < (p:ℝ) := by exact_mod_cast (Nat.mem_primeFactors.mp hp).1.pos
  field_simp
  ring

namespace Parts
variable {d f : ℕ} (u : Parts d f)
include u

theorem moment (F : ℕ → ℝ) :
    (∑ r ∈ (Nat.gcd d f).divisors, mult (Nat.gcd d f) r * euler F (den d f r)) =
    euler F (core d f) *
      euler (fun p ↦ ((p:ℝ)-2)*F p + ((p:ℝ)-1)) (Nat.gcd d f) := by
  rw [← convolution (fun p ↦ ((p:ℝ)-2)*F p) (fun p ↦ (p:ℝ)-1) u.sg, mul_sum]
  apply sum_congr rfl
  intro r hr
  have hs := u.sg.squarefree_of_dvd (Nat.div_dvd_of_dvd (Nat.mem_divisors.mp hr).1)
  rw [den,euler_mul (u.sc_r hr),euler_phi hs]
  simp only [mult,choices,euler,prod_mul_distrib]
  ring

lemma phi_product :
    (core d f).totient * (Nat.gcd d f).totient ^ 2 = d.totient * f.totient := by
  rw [core,Nat.totient_mul u.clr,sq,mul_mul_mul_comm,← Nat.totient_mul u.cl,
    ← Nat.totient_mul u.cr,left_gcd,right_gcd]

lemma moment_phi :
    (∑ r ∈ (Nat.gcd d f).divisors, mult (Nat.gcd d f) r * (den d f r).totient) =
      (d.totient:ℝ) * f.totient := by
  have h : euler (fun p ↦ ((p:ℝ)-2)*((p:ℝ)-1) + ((p:ℝ)-1)) (Nat.gcd d f) =
      ((Nat.gcd d f).totient:ℝ)^2 := by
    rw [← euler_phi u.sg]
    unfold euler
    rw [← prod_pow]
    apply prod_congr rfl
    intro p _
    ring
  calc
    _ = ∑ r ∈ (Nat.gcd d f).divisors, mult (Nat.gcd d f) r *
        euler (fun p ↦ (p:ℝ)-1) (den d f r) := by
      apply sum_congr rfl
      intro r hr
      rw [euler_phi (u.sk hr)]
    _ = _ := by
      rw [u.moment,euler_phi u.sc,h,← Nat.cast_pow,← Nat.cast_mul,u.phi_product,Nat.cast_mul]

lemma moment_one :
    (∑ r ∈ (Nat.gcd d f).divisors, mult (Nat.gcd d f) r * den d f r) ≤
      (d:ℝ) * f := by
  let G : ℕ → ℝ := fun p ↦ ((p:ℝ)-2)*p + ((p:ℝ)-1)
  have h : euler G (Nat.gcd d f) ≤ (Nat.gcd d f:ℝ)^2 := by
    rw [← euler_id u.sg]
    unfold euler G
    rw [← prod_pow]
    apply prod_le_prod
    · intro p hp
      have h2 : (2:ℝ) ≤ p := by exact_mod_cast (Nat.mem_primeFactors.mp hp).1.two_le
      nlinarith
    · intro p _
      linarith [Nat.cast_nonneg (α:=ℝ) p]
  calc
    _ = ∑ r ∈ (Nat.gcd d f).divisors, mult (Nat.gcd d f) r *
        euler (fun p ↦ (p:ℝ)) (den d f r) := by
      apply sum_congr rfl
      intro r hr
      rw [euler_id (u.sk hr)]
    _ ≤ _ := by
      rw [u.moment,euler_id u.sc]
      refine (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α:=ℝ) (core d f))).trans_eq ?_
      exact_mod_cast (core_gcd (d:=d) (f:=f))

lemma row_factor :
    row d f = euler factor (left d f) * (1 / (Nat.gcd d f:ℝ)^2) := by
  let A := fun p : ℕ ↦ if p ∣ f then 1/(p:ℝ)^2 else factor p
  have hleft : (left d f).Coprime f := by
    have h := u.clr.mul_right u.cl
    rwa [right_gcd] at h
  have he : euler A (left d f) = euler factor (left d f) := by
    apply prod_congr rfl
    intro p hp
    have hpt := (Nat.mem_primeFactors.mp hp).1
    have hcp := hleft.of_dvd_left (Nat.mem_primeFactors.mp hp).2.1
    exact ite_eq_right (hpt.coprime_iff_not_dvd.mp hcp)
  have hg : euler A (Nat.gcd d f) = 1/(Nat.gcd d f:ℝ)^2 := by
    have hi : ∀ p ∈ (Nat.gcd d f).primeFactors, A p = 1/(p:ℝ)^2 := by
      intro p hp
      exact ite_eq_left ((Nat.mem_primeFactors.mp hp).2.1.trans (Nat.gcd_dvd_right d f))
    unfold euler
    rw [prod_congr rfl hi,prod_div_distrib,prod_const_one,prod_pow]
    exact congrArg (fun z : ℝ ↦ 1/z^2) (euler_id u.sg)
  change euler A d = _
  exact (congrArg (euler A) (left_gcd (d:=d) (f:=f)).symm).trans
    ((euler_mul u.cl A).trans (by rw [he,hg]))

lemma moment_cube :
    (∑ r ∈ (Nat.gcd d f).divisors, mult (Nat.gcd d f) r *
      ((den d f r:ℝ)^3 * density (den d f r))) ≤
      (d:ℝ)^2*d.totient*(f:ℝ)^3*row d f := by
  calc
    _ = ∑ r ∈ (Nat.gcd d f).divisors, mult (Nat.gcd d f) r * euler cube (den d f r) := by
      apply sum_congr rfl
      intro r hr
      rw [euler_cube (u.sk hr)]
    _ ≤ euler cube (core d f) * ((Nat.gcd d f).totient * (Nat.gcd d f:ℝ)^3) := by
      rw [u.moment]
      exact mul_le_mul_of_nonneg_left (cube_bad u.sg) (euler_cube_pos _)
    _ ≤ euler cube (left d f) * (right d f:ℝ)^3 *
        ((Nat.gcd d f).totient * (Nat.gcd d f:ℝ)^3) := by
      rw [core,euler_mul u.clr]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (euler_cube_le u.sr) (euler_cube_pos _)) (by positivity)
    _ = _ := by
      have h0 : 0 < (Nat.gcd d f:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero u.sg.ne_zero
      have hφ : (d.totient:ℝ) = (left d f).totient * ((Nat.gcd d f).totient:ℝ) := by
        rw [← Nat.cast_mul,← Nat.totient_mul u.cl,left_gcd]
      have h₁ : (d:ℝ) = left d f * (Nat.gcd d f:ℝ) := by rw [← Nat.cast_mul,left_gcd]
      have h₂ : (f:ℝ) = right d f * (Nat.gcd d f:ℝ) := by rw [← Nat.cast_mul,right_gcd]
      rw [cube_good u.sl,u.row_factor,hφ,h₁,h₂]
      field_simp

end Parts
end Ptwo.Local
