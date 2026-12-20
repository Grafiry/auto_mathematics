import Ptwo.AllRange
import Ptwo.FinishExact
import Ptwo.GramCoarse
import Ptwo.GramNormalized

/-! Integers with at most two prime factors, with multiplicity,
strictly between the squares of consecutive real bases. -/
namespace Ptwo
open Finset

/-- The range above the Büthe input is independent of that input. -/
theorem large_range (hR : Rosser23) (hA : AxlerProduct)
    (hD : DickmanLaw) (hF : Full.RamareAkhilesh) :
    ∀ x : ℝ, 1 ≤ x → 21.75 ≤ Real.log (x+1) →
      (x+1/2)/(210 * Real.log (x+1)) < ((counted x).card:ℝ) := by
  intro x hx hl
  rw [count_eq]
  exact large_with_rows hR hA hD hF Finish.exactRows x hx hl

/-- Strict count for every real x with log(x+1) ≥ 14. -/
theorem quantitative_real_squares (hB : Buthe) (hR : Rosser23) (hA : AxlerProduct)
    (hD : DickmanLaw) (hF : Full.RamareAkhilesh) :
    ∀ x : ℝ, 1 ≤ x → 14 ≤ Real.log (x+1) →
      (x+1/2)/(210 * Real.log (x+1)) <
        (((Ioo ⌊x^2⌋ ⌈(x+1)^2⌉).filter
          (fun m : ℤ => m.natAbs.primeFactorsList.length ≤ 2)).card:ℝ) :=
  integer_count (quantitative hB (large_with_rows hR hA hD hF Finish.exactRows))

/-- The main existence theorem, with both endpoints strict. -/
theorem real_squares (hB : Buthe) (hR : Rosser23) (hA : AxlerProduct)
    (hD : DickmanLaw) (hF : Full.RamareAkhilesh) :
    ∀ x : ℝ, 1 ≤ x → ∃ m : ℤ,
      x^2 < (m:ℝ) ∧ (m:ℝ) < (x+1)^2 ∧ m.natAbs.primeFactorsList.length ≤ 2 :=
  integer_witness (existence hB (large_with_rows hR hA hD hF Finish.exactRows))

/-- Original problem for positive integer bases. -/
theorem integer_squares (hB : Buthe) (hR : Rosser23) (hA : AxlerProduct)
    (hD : DickmanLaw) (hF : Full.RamareAkhilesh) :
    ∀ n : ℕ, 0 < n → ∃ m : ℕ,
      n^2 < m ∧ m < (n+1)^2 ∧ m.primeFactorsList.length ≤ 2 := by
  intro n hn
  obtain ⟨m,hl,hu,ho⟩ := existence hB (large_with_rows hR hA hD hF Finish.exactRows)
    n (by exact_mod_cast hn)
  exact ⟨m,by exact_mod_cast hl,by exact_mod_cast hu,ho⟩

end Ptwo
