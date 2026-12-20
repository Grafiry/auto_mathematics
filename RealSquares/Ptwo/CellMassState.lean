import Ptwo.CellMassCopy

/-!
# Induction invariants for the odd prime cells

The state records functions of the remaining logarithmic budget. The
required comparisons hold up to an arbitrary fixed budget R, so a
finite depth suffices on each cell. Label 1 in marg records total mass.
-/

noncomputable section
open Finset
namespace Ptwo.CellMass

structure Stats (j : ℝ → ℝ) (P : Finset ℕ) (a R : ℝ) (S : Finset ℕ)
    (f : ℕ → ℝ → ℝ) : Prop where
  total : ∀ r ≤ R, marg S f 1 r = F j a r
  lower : ∀ q ∈ P, 3 ≤ q → ∀ r ≤ R, F j a (r-right q) ≤ marg S f q r
  upper : ∀ q ∈ P, 3 ≤ q → ∀ r ≤ R, marg S f q r ≤ factor q * F j a (r-T q)
  pair : ∀ q ∈ P, ∀ v ∈ P, q ≠ v → 3 ≤ q → 3 ≤ v → ∀ r ≤ R,
    F j a (r-(right q+right v)) ≤ marg S f (q*v) r

structure State (j : ℝ → ℝ) (P : Finset ℕ) (a R : ℝ) (S : Finset ℕ)
    (f : ℕ → ℝ → ℝ) : Prop where
  one : 1 ∈ S
  first : f 1 = F j (T 3)
  sf : ∀ d ∈ S, Squarefree d
  odd : Fresh S 2
  supp : ∀ d ∈ S, ∀ q ∈ d.primeFactors, q ∈ P
  cont : ∀ d ∈ S, Continuous (f d)
  nn : ∀ d ∈ S, ∀ r, 0 ≤ f d r
  cap : ∀ d ∈ S, ∀ r ≤ R, f d r ≤ F j (T 3) (r-Real.log d/lam)/d.totient
  stats : Stats j P a R S f

variable {j : ℝ → ℝ} {S : Finset ℕ} {f : ℕ → ℝ → ℝ} {a R : ℝ} {p q : ℕ}

theorem below_three : below 3 = {2} := by
  ext q
  rw [mem_below, mem_singleton]
  constructor
  · rintro ⟨hl,hp⟩
    have hq : q < 3 := by exact_mod_cast hl
    have := hp.two_le
    omega
  · rintro rfl
    exact ⟨by norm_num, Nat.prime_two⟩

theorem base_state (hj : Profile j) (R : ℝ) :
    State j (below 3) (T 3) R {1} (fun _ => F j (T 3)) := by
  refine ⟨by simp, rfl, ?_, ?_, ?_, fun _ _ => F_cont hj _, fun _ _ => F_nonneg hj (T_pos _),
    ?_, ?_⟩
  · intro d hd
    rw [mem_singleton.mp hd]
    exact squarefree_one
  · intro d hd
    rw [mem_singleton.mp hd]
    exact Nat.prime_two.not_dvd_one
  · intro d hd
    simp [mem_singleton.mp hd]
  · intro d hd r _
    simp [mem_singleton.mp hd]
  · constructor
    · intro r _
      simp [marg,Gram.J]
    · intro q hq h
      simp [below_three] at hq
      omega
    · intro q hq h
      simp [below_three] at hq
      omega
    · intro q hq v hv _ h
      simp [below_three] at hq
      omega

theorem prime_fresh (h : State j (below p) a R S f) (hp : p.Prime) : Fresh S p := by
  intro d hd he
  have hp' := h.supp d hd p (Nat.mem_primeFactors.mpr ⟨hp,he,(h.sf d hd).ne_zero⟩)
  exact (lt_irrefl (p:ℝ)) (mem_below.mp hp').1

theorem earlier_coprime (hp : p.Prime) (hq : q ∈ below p) : q.Coprime p :=
  (Nat.coprime_primes (mem_below.mp hq).2 hp).mpr
    (Nat.cast_lt.mp (mem_below.mp hq).1).ne

theorem right_pos {p : ℕ} (hp : p.Prime) : 0 < right p :=
  (T_pos _).trans (right_gt hp)

end Ptwo.CellMass
