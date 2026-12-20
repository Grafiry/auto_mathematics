import Ptwo.Cells

/-! Common interface for the normalized Dickman integral.
The profile hypotheses will be derived separately. -/
noncomputable section
namespace Ptwo
def F (j : ℝ → ℝ) (t r : ℝ) := t*j (r/t)
structure Profile (j : ℝ → ℝ) : Prop where
  cont : Continuous j
  mono : Monotone j
  neg : ∀ r : ℝ, r ≤ 0 → j r = 0
  unit : ∀ r : ℝ, 0 ≤ r → r ≤ 1 → j r = r
  cap : ∀ r : ℝ, j r ≤ eg
  dt : ∀ t r : ℝ, 0 < t → HasDerivAt (fun v : ℝ => F j v r) (F j t (r-t)/t) t
end Ptwo
