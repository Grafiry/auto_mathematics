import Ptwo.Small

/-! The integer endpoints are strict at both ends. We identify the finite
cardinality for integers with the cardinality used by the sieve. -/
noncomputable section
open Finset
namespace Ptwo

def counted (x : ℝ) : Finset ℤ :=
  (Ioo ⌊x^2⌋ ⌈(x+1)^2⌉).filter fun m => m.natAbs.primeFactorsList.length ≤ 2

theorem mem_counted {x : ℝ} {m : ℤ} :
    m ∈ counted x ↔ x^2 < (m:ℝ) ∧ (m:ℝ) < (x+1)^2 ∧ m.natAbs.primeFactorsList.length ≤ 2 := by
  rw [counted,mem_filter,mem_Ioo,Int.floor_lt,Int.lt_ceil,and_assoc]

theorem mem_natural {x : ℝ} {m : ℕ} :
    m ∈ hits x ↔ x^2 < (m:ℝ) ∧ (m:ℝ) < (x+1)^2 ∧ m.primeFactorsList.length ≤ 2 := by
  rw [hits,Finset.mem_filter,band,Finset.mem_filter,Finset.mem_Icc,Omega]
  constructor
  · exact fun h => ⟨h.1.2.1,h.1.2.2,h.2⟩
  · rintro ⟨hl,hu,hp⟩
    have hm : 0 < (m:ℝ) := (sq_nonneg x).trans_lt hl
    exact ⟨⟨⟨by exact_mod_cast hm,Nat.le_floor hu.le⟩,hl,hu⟩,hp⟩

theorem count_eq (x : ℝ) : (counted x).card = (hits x).card := by
  symm
  apply Finset.card_bij (fun (m:ℕ) _ => (m:ℤ))
  · intro m hm
    rwa [mem_counted,Int.cast_natCast,Int.natAbs_natCast,← mem_natural]
  · exact fun _ _ _ _ he => Nat.cast_injective he
  · intro m hm
    have h₀ : (0:ℝ) < m := (sq_nonneg x).trans_lt (mem_counted.mp hm).1
    have h₁ : 0 < m := by exact_mod_cast h₀
    have he := Int.natAbs_of_nonneg h₁.le
    refine ⟨m.natAbs,?_,he⟩
    rw [mem_natural]
    simpa only [← Int.cast_natCast (R:=ℝ) m.natAbs,he] using mem_counted.mp hm

theorem integer_witness (h : Existence) (x : ℝ) (hx : 1 ≤ x) :
    ∃ m : ℤ, x^2 < (m:ℝ) ∧ (m:ℝ) < (x+1)^2 ∧ m.natAbs.primeFactorsList.length ≤ 2 := by
  obtain ⟨m,hl,hu,hp⟩ := h x hx
  refine ⟨m,?_⟩
  rw [Int.cast_natCast,Int.natAbs_natCast]
  exact ⟨hl,hu,hp⟩

theorem integer_count (h : Quantitative) (x : ℝ) (hx : 1 ≤ x) (hl : 14 ≤ Real.log (x+1)) :
    (x+1/2)/(210*Real.log (x+1)) < ((counted x).card:ℝ) := by
  rw [count_eq]
  exact h x hx hl
end Ptwo
