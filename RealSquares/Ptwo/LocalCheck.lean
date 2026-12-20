import Ptwo.LocalGrowth

/-! Kernel-checked integer certificate for all remaining rows. It suffices
to examine subsets of the nine primes below 29, and for each such subset
only the heights below its analytic threshold. -/
open Finset
namespace Ptwo.Local.Check

def num : List ℕ → ℕ → ℕ
  | [], n => n*(n+1)*(2*n+1)
  | p::ps, n => (p*p+p+1)*num ps n - p*p*p*(p+1)*num ps (n/p)

def mag (ps : List ℕ) := (ps.map (fun p => 2*p*p+2*p+1)).prod

def untilN (d : ℕ) (ps : List ℕ) := 400*mag ps/(49*d*d)

def checkD (ps : List ℕ) : Bool :=
  let d := ps.prod
  (List.range' d (untilN d ps + 1 - d)).all fun n =>
    decide (1000*num ps n ≤ (if n < 20 then 1000 else 415)*6*d*d*n*n*n)

def allCheck : List ℕ → List ℕ → Bool
  | [], ps => checkD ps
  | p::t, ps => allCheck t ps && allCheck t (p::ps)

def primes : List ℕ := [2,3,5,7,11,13,17,19,23]

set_option maxHeartbeats 2000000 in
theorem verified : allCheck primes [] = true := by decide +kernel

lemma select (S : Finset ℕ) (xs ps : List ℕ) (h : allCheck xs ps = true) :
    checkD ((xs.filter (fun p ↦ decide (p ∈ S))).reverse ++ ps) = true := by
  induction xs generalizing ps with
  | nil => simpa [allCheck] using h
  | cons p xs ih =>
    rw [allCheck, Bool.and_eq_true] at h
    by_cases hp : p ∈ S
    · simpa [hp] using ih (p::ps) h.2
    · simpa [hp] using ih ps h.1

lemma small_factors {p : ℕ} (hp : p.Prime) (ht : p < 29) : p ∈ primes := by
  interval_cases p <;> norm_num [primes] <;> norm_num at hp

lemma checked_list {d : ℕ} (hd : Squarefree d)
    (hsmall : ∀ p ∈ d.primeFactors, p < 29) :
    ∃ ps : List ℕ, ps.prod = d ∧ (∀ p ∈ ps, p.Prime) ∧ checkD ps = true := by
  let ps := (primes.filter (fun p ↦ decide (p ∈ d.primeFactors))).reverse
  have he : ps.toFinset = d.primeFactors := by
    ext p
    simp only [ps,List.toFinset_reverse,List.mem_toFinset,List.mem_filter,decide_eq_true_eq]
    exact and_iff_right_of_imp fun hp ↦
      small_factors (Nat.mem_primeFactors.mp hp).1 (hsmall p hp)
  have hn : ps.Nodup := by
    unfold ps
    rw [List.nodup_reverse]
    apply List.Nodup.filter
    decide
  refine ⟨ps,?_,?_,?_⟩
  · have ht := List.prod_toFinset id hn
    rw [he,List.map_id] at ht
    exact ht.symm.trans (Nat.prod_primeFactors_of_squarefree hd)
  · intro p hp
    have h : p ∈ d.primeFactors := by rw [← he]; exact List.mem_toFinset.mpr hp
    exact (Nat.mem_primeFactors.mp h).1
  · simpa [ps] using select d.primeFactors primes [] verified

/-- A nonnegative scaled numerator permits subtraction in the natural numbers.
The cast-subtraction side condition is part of the proof. -/
lemma num_spec (ps : List ℕ) (hps : ∀ p ∈ ps, p.Prime) (hs : Squarefree ps.prod) (n : ℕ) :
    (num ps n:ℝ) = 6*(ps.prod:ℝ)^2 * rowSum ps.prod n := by
  induction ps generalizing n with
  | nil =>
    rw [num,List.prod_nil,rowSum_one]
    push_cast
    ring
  | cons p ps ih =>
    rw [List.prod_cons] at hs ⊢
    obtain ⟨hcp,_,hd⟩ := Nat.squarefree_mul_iff.mp hs
    have hp := hps p (by simp)
    have hp0 : 0 < (p:ℝ) := by exact_mod_cast hp.pos
    have ih' := ih (fun r hr ↦ hps r (List.mem_cons_of_mem _ hr)) hd
    let A := (p*p+p+1)*num ps n
    let B := p*p*p*(p+1)*num ps (n/p)
    have he : (A:ℝ) - B = 6*((p*ps.prod:ℕ):ℝ)^2 * rowSum (p*ps.prod) n := by
      unfold A B
      push_cast
      rw [ih' n,ih' (n/p),rowSum_step hp hd hcp]
      push_cast
      unfold factor
      field_simp
    have hle : B ≤ A := by
      apply (Nat.cast_le (α:=ℝ)).mp
      apply sub_nonneg.mp
      rw [he]
      exact mul_nonneg (by positivity) (rowSum_nonneg _ _)
    exact (Nat.cast_sub hle).trans he

lemma mag_spec (ps : List ℕ) (hps : ∀ p ∈ ps, p.Prime) (hs : Squarefree ps.prod) :
    (mag ps:ℝ) = growth ps.prod * (ps.prod:ℝ)^2 := by
  induction ps with
  | nil => simp [mag,growth,euler]
  | cons p ps ih =>
    rw [List.prod_cons] at hs ⊢
    obtain ⟨hcp,_,hd⟩ := Nat.squarefree_mul_iff.mp hs
    have hp := hps p (by simp)
    have hp0 : 0 < (p:ℝ) := by exact_mod_cast hp.pos
    have hg : growth (p*ps.prod) = grow p * growth ps.prod :=
      Trig.sf_prod grow hp hd hcp
    have hmag : mag (p::ps) = (2*p*p+2*p+1)*mag ps := rfl
    rw [hmag,Nat.cast_mul,ih (fun r hr ↦ hps r (List.mem_cons_of_mem _ hr)) hd,hg]
    push_cast
    unfold grow
    field_simp

lemma checked_bound {n : ℕ} (ps : List ℕ) (hps : ∀ p ∈ ps, p.Prime)
    (hs : Squarefree ps.prod) (hc : checkD ps = true) (hn : ps.prod ≤ n) :
    rowSum ps.prod n ≤ (if n < 20 then (1:ℝ) else 0.415) * (n:ℝ)^3 := by
  have hd : 0 < ps.prod := Nat.pos_of_ne_zero hs.ne_zero
  have hd' : 0 < (ps.prod:ℝ) := by exact_mod_cast hd
  by_cases h : n ≤ untilN ps.prod ps
  · have hm : n ∈ List.range' ps.prod (untilN ps.prod ps+1-ps.prod) :=
      List.mem_range'_1.mpr ⟨hn,by omega⟩
    have he := of_decide_eq_true ((List.all_eq_true.mp hc) n hm)
    apply (mul_le_mul_iff_right₀ (show 0 < 1000*(6*(ps.prod:ℝ)^2) by positivity)).mp
    rw [mul_assoc 1000,← num_spec ps hps hs n]
    by_cases h20 : n < 20
    · simp only [h20,↓reduceIte] at he ⊢
      have hh : (1000:ℝ)*num ps n ≤ 1000*6*ps.prod*ps.prod*n*n*n := by exact_mod_cast he
      exact hh.trans_eq (by ring)
    · simp only [h20,↓reduceIte] at he ⊢
      have hh : (1000:ℝ)*num ps n ≤ 415*6*ps.prod*ps.prod*n*n*n := by exact_mod_cast he
      exact hh.trans_eq (by ring)
  · have hnat := (Nat.div_lt_iff_lt_mul (show 0 < 49*ps.prod*ps.prod by positivity)).mp
      (lt_of_not_ge h)
    have hcast : 400*(mag ps:ℝ) < (n:ℝ)*(49*ps.prod*ps.prod) := by exact_mod_cast hnat
    rw [mag_spec ps hps hs] at hcast
    have hm : 400 * growth ps.prod ≤ 49 * (n:ℝ) := by
      apply (mul_le_mul_iff_left₀ (sq_pos_of_pos hd')).mp
      linarith
    exact (medium_rows hs hm).trans
      (mul_le_mul_of_nonneg_right (by split <;> norm_num) (by positivity))

end Ptwo.Local.Check

namespace Ptwo.Local

theorem checked_rows {d M : ℕ} (hd : Squarefree d) (hM : d ≤ M) :
    rowSum d M ≤ (if M < 20 then (1:ℝ) else 0.415) * (M:ℝ)^3 := by
  by_cases hs : ∀ p ∈ d.primeFactors, p < 29
  · obtain ⟨ps,he,hp,hc⟩ := Check.checked_list hd hs
    subst d
    exact Check.checked_bound ps hp hd hc hM
  push Not at hs
  obtain ⟨p,hp,h29⟩ := hs
  have h := (growth_large_prime hd hp h29).trans
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hM) (by norm_num))
  exact (medium_rows hd h).trans
    (mul_le_mul_of_nonneg_right (by split <;> norm_num) (by positivity))

end Ptwo.Local
