import Ptwo.Product

/-! Alternative source check for Axler's product step. This supplementary
argument uses the reciprocal-prime sum and the log-product tail. No
reliance on the misprinted final parenthesis in (6.3). -/
noncomputable section
open Ptwo Finset Real
namespace ProductAudit

def primes (x : ℝ) := Nat.primesLE ⌊x⌋₊
def sumRec (x : ℝ) := ∑ p ∈ primes x, 1/(p:ℝ)
def term (p : ℕ) := Real.log (1-1/(p:ℝ)) + 1/(p:ℝ)
def tail (B x : ℝ) := B - Real.eulerMascheroniConstant - ∑ p ∈ primes x, term p

/-- Axler 2018 (5.2), Proposition 7 and Rosser–Schoenfeld 1962 p. 87.
B is the common Meissel–Mertens constant. Only x ≥ 50,000,000 is needed. -/
def ReciprocalAndTail : Prop :=
  ∃ B : ℝ, ∀ x : ℝ, 50000000 ≤ x →
    |sumRec x - Real.log (Real.log x) - B| ≤ merr (Real.log x) ∧
    -(1.02/((x-1)*Real.log x)) ≤ tail B x ∧ tail B x ≤ 0

lemma log_product (B x : ℝ) :
    Real.log (closedT x) = sumRec x - B + tail B x := by
  have hp (p : ℕ) (h : p ∈ primes x) : p.Prime := (Nat.mem_primesLE.mp h).2
  have he (p : ℕ) (h : p ∈ primes x) : 0 < factor p := zero_lt_one.trans (factor_gt (hp _ h))
  have hs : (∑ p ∈ primes x, Real.log (factor p)) =
      sumRec x - ∑ p ∈ primes x, term p := by
    unfold sumRec
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun p h => ?_
    have hm := prime_gt (hp _ h)
    have h₀ : 0 < (p:ℝ) := by linarith
    have h₁ : 0 < (p:ℝ) - 1 := by linarith
    have hv : factor p = (1-1/(p:ℝ))⁻¹ := by
      rw [factor]
      rw [show 1-1/(p:ℝ) = ((p:ℝ)-1)/p by field_simp,inv_div]
    rw [hv,Real.log_inv,term]
    ring
  have ht := prod_pos he
  change Real.log (eg⁻¹ * ∏ p ∈ primes x, factor p) = _
  rw [Real.log_mul (inv_ne_zero eg_pos.ne') ht.ne', Real.log_prod (fun p h => (he p h).ne'),
      hs,Real.log_inv,eg, Real.log_exp, tail]
  ring

theorem product (h : ReciprocalAndTail) : AxlerProduct := by
  obtain ⟨B,h⟩ := h
  intro x hx
  obtain ⟨h₁,h₂,h₃⟩ := h x hx
  have hu : 0 < Real.log x := Real.log_pos (by linarith)
  have hp : 0 < closedT x :=
    mul_pos (inv_pos.mpr eg_pos) (prod_pos fun _ h =>
      zero_lt_one.trans (factor_gt (Nat.mem_primesLE.mp h).2))
  have he := log_product B x
  rw [abs_le] at h₁
  constructor
  · have hl : Real.log (closedT x) - merr (Real.log x) ≤ Real.log (Real.log x) := by
      linarith only [he,h₁.2,h₃]
    have hf := Real.exp_le_exp.mpr hl
    rw [sub_eq_add_neg,exp_add,exp_log hp,exp_log hu,mul_comm] at hf
    exact (mul_le_mul_of_nonneg_right (by linarith only [Real.add_one_le_exp (-(merr (log x)))] :
      1 - merr (log x) ≤ Real.exp (-(merr (log x)))) hp.le).trans hf
  · have hl : Real.log (Real.log x) ≤ Real.log (closedT x) + (merr (Real.log x) +
        1.02/((x-1)*Real.log x)) := by linarith only [he,h₁.1,h₂]
    have hf := Real.exp_le_exp.mpr hl
    rwa [exp_add,exp_log hp,exp_log hu] at hf
#print axioms product
end ProductAudit
