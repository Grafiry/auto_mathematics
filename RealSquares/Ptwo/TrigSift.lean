import Ptwo.TrigLattice
import Mathlib.Data.Nat.Factorization.Induction

/-! The arithmetic identity for adding one prime to a reduced numerator
sum. It is used both for the actual modes and for the exact cubic bound. -/
noncomputable section
open Finset
open scoped BigOperators
namespace Ptwo.Trig

lemma sf_induction {P : ℕ → Prop} (one : P 1)
    (step : ∀ p d : ℕ, p.Prime → Squarefree d → p.Coprime d → P d → P (p*d))
    (d : ℕ) (hd : Squarefree d) : P d := by
  induction d using induction_on_primes with
  | zero => exact False.elim (hd.ne_zero rfl)
  | one => exact one
  | prime_mul p d hp ih =>
    obtain ⟨hcp,_,hd'⟩ := Nat.squarefree_mul_iff.mp hd
    exact step p d hp hd' hcp (ih hd')

lemma sf_prod {α : Type*} [CommMonoid α] (f : ℕ → α) {p d : ℕ}
    (hp : p.Prime) (hd : Squarefree d) (hcp : p.Coprime d) :
    (∏ r ∈ (p*d).primeFactors, f r) = f p * ∏ r ∈ d.primeFactors, f r := by
  have hnp : p ∉ d.primeFactors := fun h ↦
    (hp.coprime_iff_not_dvd.mp hcp) (Nat.mem_primeFactors.mp h).2.1
  rw [Nat.primeFactors_mul hp.ne_zero hd.ne_zero,hp.primeFactors,
    singleton_union,prod_insert hnp]

lemma phi_prime {p : ℕ} (hp : p.Prime) :
    (p.totient:ℝ) = p - 1 := by
  rw [Nat.totient_prime hp, Nat.cast_sub hp.one_le, Nat.cast_one]

section
variable {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]

def sieve (d : ℕ) (f : ℕ → E) (n : ℕ) := if d.Coprime n then f n else 0

def reduced (d : ℕ) (f : ℕ → E) := ∑' n, sieve d f n

lemma sieve_summable (d : ℕ) {f : ℕ → E} (hf : Summable f) :
    Summable (sieve d f) := by
  convert! hf.indicator {n | d.Coprime n} using 1
  ext n
  simp [Set.indicator,sieve]

omit [CompleteSpace E] in
@[simp] lemma reduced_one (f : ℕ → E) : reduced 1 f = ∑' n, f n := by
  simp [reduced,sieve]

lemma reduced_prime {p d : ℕ} (hp : p.Prime) (hcp : p.Coprime d)
    {f g : ℕ → E} (hf : Summable f) (hfg : ∀ n, f (p*n) = g n) :
    reduced (p*d) f = reduced d f - reduced d g := by
  have hi : Function.Injective (fun n : ℕ ↦ p*n) := fun _ _ h ↦ Nat.mul_left_cancel hp.pos h
  let u := fun n ↦ sieve d f n - sieve (p*d) f n
  have hs : Function.support u ⊆ Set.range (fun n : ℕ ↦ p*n) := by
    intro n hn
    by_cases h : p ∣ n
    · obtain ⟨k,hk⟩ := h
      exact ⟨k,hk.symm⟩
    · exact False.elim (hn (by simp [u,sieve,Nat.coprime_mul_iff_left,
        hp.coprime_iff_not_dvd,h]))
  have he : ∀ n, u (p*n) = sieve d g n := by
    intro n
    have hc : d.Coprime p := hcp.symm
    have hnp : ¬ p.Coprime (p*n) := fun h ↦ hp.coprime_iff_not_dvd.mp h (dvd_mul_right _ _)
    have he : d.Coprime (p*n) ↔ d.Coprime n := Nat.coprime_mul_iff_right.trans (and_iff_right hc)
    simp [u,sieve,Nat.coprime_mul_iff_left,hnp,he,hfg]
  have hsum := hi.tsum_eq hs
  simp only [he,u] at hsum
  rw [(sieve_summable d hf).tsum_sub (sieve_summable (p*d) hf)] at hsum
  unfold reduced
  rw [hsum, sub_sub_cancel]

end

def density (d : ℕ) : ℝ := ∏ p ∈ d.primeFactors, (1 - 1/(p:ℝ)^3)
def sign (d : ℕ) : ℝ := ∏ _p ∈ d.primeFactors, (-1:ℝ)

lemma abs_sign (d : ℕ) : |sign d| = 1 := by simp [sign,abs_pow]

lemma density_nonneg (d : ℕ) : 0 ≤ density d := by
  apply prod_nonneg
  intro p hp
  have h : (1:ℝ) ≤ p := by exact_mod_cast (Nat.mem_primeFactors.mp hp).1.one_le
  exact sub_nonneg.mpr (one_div_le_one_div_of_le zero_lt_one (one_le_pow₀ h) |>.trans_eq
    (by norm_num))

lemma reduced_cube (d : ℕ) (hd : Squarefree d) :
    reduced d (fun n ↦ 1/(n:ℝ)^3) = zeta 3 * density d := by
  refine sf_induction (P := fun k ↦ reduced k (fun n ↦ 1/(n:ℝ)^3) = zeta 3 * density k)
    ?_ ?_ d hd
  · simp [density,zeta]
  · intro p d hp hd hcp ih
    have h : ∀ n : ℕ, 1 / ((p*n:ℕ):ℝ)^3 = 1/(p:ℝ)^3 * (1/(n:ℝ)^3) := by
      intro n
      rw [Nat.cast_mul,mul_pow]
      simp [div_eq_mul_inv,mul_comm]
    rw [reduced_prime hp hcp summable_cube h, ih]
    have he : reduced d (fun n ↦ 1/(p:ℝ)^3 * (1/(n:ℝ)^3)) =
        1/(p:ℝ)^3 * reduced d (fun n ↦ 1/(n:ℝ)^3) := by
      simp only [reduced,sieve,← tsum_mul_left,mul_ite,mul_zero]
    rw [he,ih]
    unfold density
    rw [sf_prod _ hp hd hcp]
    ring

end Ptwo.Trig
