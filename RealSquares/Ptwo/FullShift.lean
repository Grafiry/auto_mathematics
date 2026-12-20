import Ptwo.FullSupport

/-!
# Exact shift of a prime in the full support

An extra predicate stable under multiplication by q is retained, so
the same identity can be applied twice for distinct marked primes.
All shifts preserve both continuous weight parameters.
-/

noncomputable section
open Finset Real
namespace Ptwo.Full

open Classical in
def restrict (P : ℕ → Prop) (r : ℝ) := (support r).filter P

def partialF (P : ℕ → Prop) (k c r : ℝ) := ∑ d ∈ restrict P r, weight k c r d

def omitQ (P : ℕ → Prop) (q : ℕ) (d : ℕ) := P d ∧ ¬ q ∣ d

def withQ (P : ℕ → Prop) (q : ℕ) (d : ℕ) := P d ∧ q ∣ d

def Stable (P : ℕ → Prop) (q : ℕ) := ∀ d : ℕ, P (q*d) ↔ P d

variable {r s k c : ℝ} {q d : ℕ} {P : ℕ → Prop}

theorem partial_mono (P : ℕ → Prop) (hk : 0 ≤ k) (hc : 0 ≤ c) :
    Monotone (partialF P k c) := by
  classical
  intro r s hrs
  have hsub : restrict P r ⊆ restrict P s := by
    intro d hd
    obtain ⟨hd,hp⟩ := mem_filter.mp hd
    exact mem_filter.mpr ⟨support_mono hrs hd,hp⟩
  exact (sum_le_sum (s:=restrict P r) (fun d _ => weight_mono hk hc hrs d)).trans
    (sum_le_sum_of_subset_of_nonneg hsub (fun d _ _ => weight_nonneg _ _ hc d))

theorem partial_decomp (P : ℕ → Prop) (q : ℕ) (k c r : ℝ) :
    partialF P k c r = partialF (omitQ P q) k c r + partialF (withQ P q) k c r := by
  classical
  simp only [partialF,restrict,omitQ,withQ,sum_filter]
  rw [← sum_add_distrib]
  exact sum_congr rfl fun d _ => by by_cases h : q ∣ d <;> simp [h]

theorem support_mul (hp : q.Prime) :
    q*d ∈ support r ↔ d ∈ support (r-log q) ∧ ¬q ∣ d := by
  have hq : 0 < (q:ℝ) := by exact_mod_cast hp.pos
  rw [mem_support,mem_support,Nat.squarefree_mul_iff,hp.coprime_iff_not_dvd,exp_sub,
    exp_log hq, le_div_iff₀ hq,Nat.cast_mul,mul_comm (q:ℝ)]
  have hs := hp.prime.squarefree
  tauto

theorem weight_mul (hp : q.Prime) (hd : 0 < d) (hqd : ¬ q ∣ d) (k c r : ℝ) :
    ((q:ℝ)-1) * weight k c r (q*d) = weight k c (r-log q) d := by
  have hp₁ : 1 < (q:ℝ) := by exact_mod_cast hp.one_lt
  have hq := sub_pos.mpr hp₁
  have ht : 0 < (d.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hd
  have hq' := zero_lt_one.trans hp₁
  rw [weight,weight,Nat.totient_mul (hp.coprime_iff_not_dvd.mpr hqd),
    Nat.totient_prime hp,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hp.pos,Nat.cast_one,
    Real.log_mul hq'.ne' (by exact_mod_cast hd.ne'),kernel,kernel,
    show log q + log d - r = log d - (r-log q) by ring]
  rw [← mul_assoc]
  congr 1
  field_simp

theorem shift_identity (hp : q.Prime) (hs : Stable P q) (k c r : ℝ) :
    ((q:ℝ)-1) * partialF (withQ P q) k c r = partialF (omitQ P q) k c (r-log q) := by
  classical
  unfold partialF
  rw [mul_sum]
  symm
  refine sum_bij (fun d _ => q*d) ?_ ?_ ?_ ?_
  · intro d hd
    obtain ⟨hd,hpd,hqd⟩ := mem_filter.mp hd
    exact mem_filter.mpr ⟨(support_mul hp).mpr ⟨hd,hqd⟩,
      (hs d).mpr hpd,dvd_mul_right _ _⟩
  · exact fun _ _ _ _ he => Nat.eq_of_mul_eq_mul_left hp.pos he
  · intro e he
    obtain ⟨he,hpe,hqe⟩ := mem_filter.mp he
    obtain ⟨d,rfl⟩ := hqe
    obtain ⟨hd,hqd⟩ := (support_mul hp).mp he
    exact ⟨d,mem_filter.mpr ⟨hd,(hs d).mp hpe,hqd⟩,rfl⟩
  · intro d hd
    obtain ⟨hd,_,hqd⟩ := mem_filter.mp hd
    exact (weight_mul hp (support_pos hd) hqd k c r).symm

theorem restricted_lower (hk : 0 ≤ k) (hc : 0 ≤ c) (hp : q.Prime) (hs : Stable P q)
    (r : ℝ) : partialF P k c (r-log q) ≤ q * partialF (withQ P q) k c r := by
  have hl : 0 ≤ log q := log_nonneg (by exact_mod_cast hp.pos)
  rw [partial_decomp P q]
  linarith only [shift_identity hp hs k c r,
    partial_mono (withQ P q) hk hc (sub_le_self r hl)]

theorem restricted_upper (hk : 0 ≤ k) (hc : 0 ≤ c) (hp : q.Prime) (hs : Stable P q)
    (r : ℝ) : q * partialF (withQ P q) k c r ≤ partialF P k c r := by
  have hl : 0 ≤ log q := log_nonneg (by exact_mod_cast hp.pos)
  rw [partial_decomp P q]
  linarith only [shift_identity hp hs k c r,
    partial_mono (omitQ P q) hk hc (sub_le_self r hl)]

theorem restricted_refined (hk : 0 ≤ k) (hc : 0 ≤ c) (hp : q.Prime) (hs : Stable P q)
    (r : ℝ) :
    q * partialF (withQ P q) k c r ≤ partialF P k c (r-log q) +
      (partialF P k c (r-log q) - partialF P k c (r-2*log q)) / ((q:ℝ)-1) := by
  have hq : 1 < (q:ℝ) := by exact_mod_cast hp.one_lt
  rw [show r-2*log q = r-log q-log q by ring, ← sub_le_iff_le_add', le_div_iff₀ (sub_pos.mpr hq)]
  have h₁ := shift_identity hp hs k c r
  have h₂ := partial_decomp P q k c (r-log q)
  have h₃ := restricted_lower hk hc hp hs (r-log q)
  have he : q * partialF (withQ P q) k c r - partialF P k c (r-log q) =
      partialF (withQ P q) k c r - partialF (withQ P q) k c (r-log q) := by
    linarith only [h₁,h₂]
  rw [he]
  linarith only [h₁,h₂,h₃]

end Ptwo.Full
