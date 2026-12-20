import Ptwo.GramBasic

/-!
# Expanding the Gram entries

The double sum over distinct constraints uses ordered pairs. A single
prime contributes q J_q on the diagonal before centering; two distinct
primes contribute the mass H_{qv} by coprimality.
-/

noncomputable section
open Finset
namespace Ptwo.Gram

variable {S Q : Finset ℕ} {g : ℕ → ℝ} {q v : ℕ}

def entry (S : Finset ℕ) (g : ℕ → ℝ) (q v : ℕ) :=
  ∑ d ∈ S, g d * indicator q d * indicator v d

theorem entry_diag (S : Finset ℕ) (g : ℕ → ℝ) (q : ℕ) :
    entry S g q q = q * J S g q := by
  rw [← indicator_sum, mul_sum]
  refine sum_congr rfl fun d _ => ?_
  unfold indicator
  split <;> ring

theorem entry_off (S : Finset ℕ) (g : ℕ → ℝ) (hq : q.Prime) (hv : v.Prime) (hne : q ≠ v) :
    entry S g q v = Hpair S g q v := by
  unfold Hpair
  rw [sum_filter, mul_sum]
  refine sum_congr rfl fun d _ => ?_
  have hiff : q*v ∣ d ↔ q ∣ d ∧ v ∣ d :=
    ⟨fun h => ⟨(dvd_mul_right q v).trans h, (dvd_mul_left v q).trans h⟩,
      fun h => ((Nat.coprime_primes hq hv).mpr hne).mul_dvd_of_dvd_of_dvd h.1 h.2⟩
  unfold indicator
  by_cases h : q ∣ d <;> by_cases h' : v ∣ d <;> simp [hiff,h,h']
  ring

theorem feature_entry (h : Data S Q g) (q v : ℕ) :
    pairing S g (feature S g q) (feature S g v) =
      entry S g q v - J S g q * J S g v / G S g := by
  calc
    _ = (∑ d ∈ S, g d * feature S g q d) * (J S g v / G S g) +
        entry S g q v - (J S g q / G S g) * (∑ d ∈ S, g d * indicator v d) := by
      rw [entry, sum_mul, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
      exact sum_congr rfl fun d _ => by unfold feature; ring
    _ = _ := by rw [feature_centered h, indicator_sum]; ring

theorem pairing_comm (S : Finset ℕ) (g f h : ℕ → ℝ) : pairing S g f h = pairing S g h f :=
  sum_congr rfl fun d _ => by ring

theorem pairing_vector (S Q : Finset ℕ) (g a f : ℕ → ℝ) :
    pairing S g f (vector S Q g a) =
      ∑ q ∈ Q, a q * pairing S g f (feature S g q) :=
  vector_pair S Q g a (fun d => g d * f d)

theorem quad_matrix (h : Data S Q g) (a : ℕ → ℝ) :
    quad S Q g a =
      ∑ q ∈ Q, ∑ v ∈ Q, (entry S g q v - J S g q * J S g v/G S g) * a q * a v := by
  rw [quad, pairing_vector]
  refine sum_congr rfl fun q _ => ?_
  rw [pairing_comm, pairing_vector, mul_sum]
  exact sum_congr rfl fun v _ => by rw [feature_entry h]; ring

theorem entry_sum (h : Data S Q g) (a : ℕ → ℝ) :
    ∑ q ∈ Q, ∑ v ∈ Q, entry S g q v * a q * a v =
      (∑ q ∈ Q, q * J S g q * a q ^ 2) +
        ∑ q ∈ Q, ∑ v ∈ Q with v ≠ q, Hpair S g q v * a q * a v := by
  rw [← sum_add_distrib]
  refine sum_congr rfl fun q hq => ?_
  rw [← sum_erase_add Q _ hq, add_comm, entry_diag]
  congr 1
  · ring
  · have he : Q.erase q = Q.filter (· ≠ q) := by
      ext v; simp [and_comm]
    rw [he]
    refine sum_congr rfl fun v hv => ?_
    obtain ⟨hv,hne⟩ := mem_filter.mp hv
    rw [entry_off _ _ (h.prime _ hq) (h.prime _ hv) hne.symm]

theorem moment_square (S Q : Finset ℕ) (g a : ℕ → ℝ) :
    ∑ q ∈ Q, ∑ v ∈ Q, J S g q * J S g v/G S g * a q * a v =
      (moment S Q g a)^2 / G S g := by
  rw [moment, sq, sum_mul_sum, div_eq_mul_inv, sum_mul]
  refine sum_congr rfl fun q _ => ?_
  rw [sum_mul]
  exact sum_congr rfl fun v _ => by ring

theorem dual_eq (h : Data S Q g) (A : ℝ) (a : ℕ → ℝ) :
    dual S Q g A a = functional S Q g A a := by
  rw [functional, quad_matrix h]
  simp only [sub_mul, sum_sub_distrib]
  rw [entry_sum h, moment_square]
  unfold dual linear moment
  ring

end Ptwo.Gram
