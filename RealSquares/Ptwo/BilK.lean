import Ptwo.BilKGeneral

/-! Three rigorous affine majorants for log K. Every finite product is
checked over rational numbers, using a rational lower bound on exp. -/
noncomputable section
open Finset Real
open scoped BigOperators
namespace Ptwo.Bil.K

private def primes83 : Finset ℕ := {2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83}

set_option maxHeartbeats 1500000 in
private lemma bound83 (k : ℕ) :
    (∏ p ∈ k.primeFactors, factor 1 4 p) ≤ Real.exp ((4:ℝ)*8.7) := by
  refine (product_bound (T:=primes83) (L:=83) (U:=89) (a:=1) (q:=4)
    (by decide +kernel) (by decide +kernel) (by norm_num)
    (by norm_num [factor]) (by norm_num [factor]) k).trans ?_
  rw [show (4:ℝ)*8.7 = ((34:ℕ):ℝ) + 0.8 by norm_num]
  refine le_trans ?_ (exp_lower 34 (by norm_num : (0:ℝ) ≤ 0.8))
  norm_num [primes83,factor]

private def primes47 : Finset ℕ := {2,3,5,7,11,13,17,19,23,29,31,37,41,43,47}

set_option maxHeartbeats 1500000 in
private lemma bound47 (k : ℕ) :
    (∏ p ∈ k.primeFactors, factor 2 7 p) ≤ Real.exp ((7:ℝ)*6.76) := by
  refine (product_bound (T:=primes47) (L:=47) (U:=53) (a:=2) (q:=7)
    (by decide +kernel) (by decide +kernel) (by norm_num)
    (by norm_num [factor]) (by norm_num [factor]) k).trans ?_
  rw [show (7:ℝ)*6.76 = ((47:ℕ):ℝ) + 0.32 by norm_num]
  refine le_trans ?_ (exp_lower 47 (by norm_num : (0:ℝ) ≤ 0.32))
  norm_num [primes47,factor]

private def primes61 : Finset ℕ := {2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61}

set_option maxHeartbeats 1500000 in
private lemma bound61 (k : ℕ) :
    (∏ p ∈ k.primeFactors, factor 4 15 p) ≤ Real.exp ((15:ℝ)*7.64) := by
  refine (product_bound (T:=primes61) (L:=61) (U:=67) (a:=4) (q:=15)
    (by decide +kernel) (by decide +kernel) (by norm_num)
    (by norm_num [factor]) (by norm_num [factor]) k).trans ?_
  rw [show (15:ℝ)*7.64 = ((114:ℕ):ℝ) + 0.6 by norm_num]
  refine le_trans ?_ (exp_lower 114 (by norm_num : (0:ℝ) ≤ 0.6))
  norm_num [primes61,factor]

end Ptwo.Bil.K

namespace Ptwo
open Bil.K

theorem kBound_quarter {R : ℝ} (hr : 1 ≤ R) :
    KBound R (Real.exp (8.7 + 1*(2*Real.log R)/4)) := by
  have h := majorant (a:=1) (q:=4) (C:=8.7) hr (by norm_num) bound83
  norm_num at h ⊢
  exact h

theorem kBound_two_sevenths {R : ℝ} (hr : 1 ≤ R) :
    KBound R (Real.exp (6.76 + 2*(2*Real.log R)/7)) := by
  have h := majorant (a:=2) (q:=7) (C:=6.76) hr (by norm_num) bound47
  norm_num at h ⊢
  exact h

theorem kBound_four_fifteenths {R : ℝ} (hr : 1 ≤ R) :
    KBound R (Real.exp (7.64 + 4*(2*Real.log R)/15)) := by
  have h := majorant (a:=4) (q:=15) (C:=7.64) hr (by norm_num) bound61
  norm_num at h ⊢
  exact h

theorem kBound_ray {R : ℝ} (hr : 1 ≤ R) :
    KBound R (Real.exp (9+(2*Real.log R)/4)) := by
  apply (kBound_quarter hr).mono
  rw [Real.exp_le_exp]
  linarith

def kEnvelope (R : ℝ) : ℝ := Real.exp (min (8.7+2*Real.log R/4)
  (min (6.76+2*(2*Real.log R)/7) (7.64+4*(2*Real.log R)/15)))

theorem kBound_envelope {R : ℝ} (hr : 1 ≤ R) : KBound R (kEnvelope R) := by
  have h := (kBound_quarter hr).min ((kBound_two_sevenths hr).min (kBound_four_fifteenths hr))
  simpa only [kEnvelope,Real.exp_monotone.map_min, one_mul] using h

end Ptwo
