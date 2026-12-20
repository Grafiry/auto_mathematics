import Ptwo.FullDefs
import Mathlib.Data.Nat.Prime.Basic

/-!
# A small exact denominator evaluator

The integer returned is φ(n) for squarefree n and zero otherwise.
Trial division needs only the primes up to 181 for n ≤ 32768.
The result is used through ordinary kernel reduction.
-/

namespace Ptwo.Full.Table

def primes : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,
  101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181]

def leaf (n : ℕ) := if n = 1 then 1 else n-1

def trial : List ℕ → ℕ → ℕ
  | [], n => leaf n
  | p::ps, n =>
    if n < p*p then leaf n
    else if n%p = 0 then
      if n%(p*p) = 0 then 0 else (p-1)*trial ps (n/p)
    else trial ps n

def den (n : ℕ) := trial primes n

private theorem leaf_ok {n : ℕ} (hn : 0 < n)
    (h : ∀ q : ℕ, q.Prime → q ∣ n → q*q ≤ n → False) :
    leaf n = if Squarefree n then n.totient else 0 := by
  by_cases he : n = 1
  · subst n
    simp [leaf]
  have hp : n.Prime := by
    by_contra hp
    exact h _ (Nat.minFac_prime he) (Nat.minFac_dvd n)
      (by simpa only [sq] using Nat.minFac_sq_le_self hn hp)
  rw [leaf,ite_eq_right he,ite_eq_left hp.prime.squarefree,Nat.totient_prime hp]

private theorem trial_ok (ps : List ℕ) {n : ℕ} (hn : 0 < n)
    (hp : ∀ p ∈ ps, Nat.Prime p) (hs : ps.Pairwise (· < ·))
    (h : ∀ q : ℕ, q.Prime → q ∣ n → q*q ≤ n → q ∈ ps) :
    trial ps n = if Squarefree n then n.totient else 0 := by
  induction ps generalizing n with
  | nil =>
    rw [trial]
    exact leaf_ok hn fun q hq hd hl => by simpa using h q hq hd hl
  | cons p ps ih =>
    have hp' := hp p (by simp)
    obtain ⟨h₁,h₂⟩ := List.pairwise_cons.mp hs
    have hp₁ : ∀ q ∈ ps, Nat.Prime q := fun q hq => hp q (List.mem_cons_of_mem _ hq)
    rw [trial]
    split
    · rename_i hsmall
      apply leaf_ok hn
      intro q hq hd hl
      have hle : p ≤ q := by
        rcases List.mem_cons.mp (h q hq hd hl) with he|he
        · exact he.ge
        · exact (h₁ q he).le
      exact (not_le.mpr hsmall) ((Nat.mul_le_mul hle hle).trans hl)
    split
    · rename_i hd
      have hpn := Nat.dvd_of_mod_eq_zero hd
      split
      · rename_i he
        have hns : ¬Squarefree n := fun hs =>
          Nat.squarefree_iff_prime_squarefree.mp hs p hp' (Nat.dvd_of_mod_eq_zero he)
        rw [ite_eq_right hns]
      · rename_i he
        have hc := hp'.coprime_iff_not_dvd.mpr
          (show ¬ p ∣ n/p from fun h' => he (Nat.mod_eq_zero_of_dvd
            ((Nat.dvd_div_iff_mul_dvd hpn).mp h')))
        have hn' : 0 < n/p := Nat.div_pos (Nat.le_of_dvd hn hpn) hp'.pos
        have hi := ih hn' hp₁ h₂ (fun q hq hdiv hle =>
          List.mem_of_ne_of_mem (by
            intro eq
            subst q
            exact (hp'.coprime_iff_not_dvd.mp hc) hdiv)
            (h q hq (hdiv.trans (Nat.div_dvd_of_dvd hpn)) (hle.trans (Nat.div_le_self _ _))))
        have hs' : Squarefree n ↔ Squarefree (n/p) := by
          conv_lhs => rw [← Nat.mul_div_cancel' hpn]
          exact (Nat.squarefree_mul hc).trans (and_iff_right hp'.prime.squarefree)
        have ht : n.totient = (p-1)*(n/p).totient := by
          conv_lhs => rw [← Nat.mul_div_cancel' hpn]
          rw [Nat.totient_mul hc,Nat.totient_prime hp']
        rw [hi,ht]
        simp only [hs']
        split <;> simp
    · rename_i hd
      exact ih hn hp₁ h₂ fun q hq hdiv hle =>
        List.mem_of_ne_of_mem (by rintro rfl; exact hd (Nat.mod_eq_zero_of_dvd hdiv))
          (h q hq hdiv hle)

theorem den_ok {n : ℕ} (hn : 0 < n) (hu : n ≤ 32768) :
    den n = if Squarefree n then n.totient else 0 := by
  have he : ∀ p : Fin 182, p.val.Prime → p.val ∈ primes := by decide +kernel
  refine trial_ok primes hn (by decide +kernel) (by decide +kernel) fun q hq _ hle => ?_
  have hlt : q < 182 := by nlinarith
  exact he ⟨q,hlt⟩ hq

end Ptwo.Full.Table
