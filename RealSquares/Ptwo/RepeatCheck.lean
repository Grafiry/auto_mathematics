import Ptwo.BilEuler

/-! Exact integer lower bounds for the mass available on the two small
squarefree supports used in the repeated-prime term. -/
noncomputable section
open Finset Real
open scoped BigOperators
namespace Ptwo.Repeat

def indices (R D : ℕ) := (Icc 1 R).filter (· ∣ D)
def weight (R d : ℕ) : ℝ := 1 / ((d.totient:ℝ)*(1+0.64*((d:ℝ)/R)^3))
def mass (R D : ℕ) : ℝ := ∑ d ∈ indices R D, weight R d

def units (R d : ℕ) : ℕ := 1000000*25*R^3/(d.totient*(25*R^3+16*d^3))
def certificate (R D : ℕ) : ℕ :=
  ((List.range' 1 R).map (fun d ↦ if d ∣ D then units R d else 0)).sum

def d19 : ℕ := 9699690
def d31 : ℕ := 200560490130

set_option maxHeartbeats 3000000 in
theorem cert19 : 4648000 ≤ certificate 36 d19 ∧ 5686000 ≤ certificate 560 d19 := by
  decide +kernel
set_option maxHeartbeats 3000000 in
theorem cert31 : 4737000 ≤ certificate 36 d31 ∧ 6162000 ≤ certificate 560 d31 := by
  decide +kernel

lemma certificate_eq (R D : ℕ) : certificate R D = ∑ d ∈ indices R D, units R d := by
  have he : (List.range' 1 R).toFinset = Icc 1 R := by
    ext i
    simp only [List.mem_toFinset,List.mem_range'_1,mem_Icc]
    omega
  unfold certificate indices
  rw [sum_filter,← he,List.sum_toFinset _ (List.nodup_range' 1)]

lemma units_le {R d : ℕ} (hr : 0 < R) (hd : 0 < d) :
    (units R d:ℝ) ≤ 1000000*weight R d := by
  have hr' : 0 < (R:ℝ) := by exact_mod_cast hr
  have hp : 0 < (d.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hd
  have hb : (units R d:ℝ) * (d.totient*(25*(R:ℝ)^3+16*(d:ℝ)^3)) ≤
      1000000*25*(R:ℝ)^3 := by
    exact_mod_cast Nat.div_mul_le_self (1000000*25*R^3) (d.totient*(25*R^3+16*d^3))
  apply (mul_le_mul_iff_left₀
    (show 0 < (d.totient*(25*(R:ℝ)^3+16*(d:ℝ)^3)) by positivity)).mp
  refine hb.trans_eq ?_
  unfold weight
  field_simp
  ring

lemma mass_cert {R D : ℕ} (hr : 0 < R) :
    (certificate R D:ℝ) ≤ 1000000*mass R D := by
  rw [certificate_eq,Nat.cast_sum,mass,mul_sum]
  exact sum_le_sum fun d hd ↦ units_le hr (mem_Icc.mp (mem_filter.mp hd).1).1

theorem mass19 : 4.648 ≤ mass 36 d19 ∧ 5.686 ≤ mass 560 d19 := by
  have h₁ : (4648000:ℝ) ≤ certificate 36 d19 := by exact_mod_cast cert19.1
  have h₂ : (5686000:ℝ) ≤ certificate 560 d19 := by exact_mod_cast cert19.2
  constructor
  · linarith only [h₁.trans (mass_cert (by norm_num))]
  · linarith only [h₂.trans (mass_cert (by norm_num))]

theorem mass31 : 4.737 ≤ mass 36 d31 ∧ 6.162 ≤ mass 560 d31 := by
  have h₁ : (4737000:ℝ) ≤ certificate 36 d31 := by exact_mod_cast cert31.1
  have h₂ : (6162000:ℝ) ≤ certificate 560 d31 := by exact_mod_cast cert31.2
  constructor
  · linarith only [h₁.trans (mass_cert (by norm_num))]
  · linarith only [h₂.trans (mass_cert (by norm_num))]

structure Allowed (D : ℕ) (Z : ℝ) : Prop where
  sf : Squarefree D
  small : ∀ q ∈ D.primeFactors, (q:ℝ) < Z

lemma allowed_of_prod {D : ℕ} {Z : ℝ} (T : Finset ℕ) (he : (∏ p ∈ T, p) = D)
    (hp : ∀ p ∈ T, p.Prime) (hz : ∀ p ∈ T, (p:ℝ) < Z) : Allowed D Z := by
  subst D
  exact ⟨Bil.sf_prod_primes hp,by rw [Nat.primeFactors_prod hp];exact hz⟩

theorem allowed19 {Z : ℝ} (hz : 23 ≤ Z) : Allowed d19 Z := by
  let T : Finset ℕ := {2,3,5,7,11,13,17,19}
  have h : ∀ p ∈ T, p < 23 := by decide +kernel
  exact allowed_of_prod T (by decide +kernel) (by decide +kernel)
    (fun p hp ↦ lt_of_lt_of_le (by exact_mod_cast h p hp) hz)

theorem allowed31 {Z : ℝ} (hz : 37 ≤ Z) : Allowed d31 Z := by
  let T : Finset ℕ := {2,3,5,7,11,13,17,19,23,29,31}
  have h : ∀ p ∈ T, p < 37 := by decide +kernel
  exact allowed_of_prod T (by decide +kernel) (by decide +kernel)
    (fun p hp ↦ lt_of_lt_of_le (by exact_mod_cast h p hp) hz)

end Ptwo.Repeat
