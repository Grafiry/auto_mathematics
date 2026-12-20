import Ptwo.Early
import Ptwo.Finish
import Ptwo.Integer

/-! The exact sums of the nineteen verified tables are used here.
All other internal prerequisites are discharged in this module. -/
namespace Ptwo

theorem large_with_rows (hR : Rosser23) (hA : AxlerProduct) (hD : DickmanLaw)
    (hF : Full.RamareAkhilesh) (hrows : Finish.ExactRows) :
    ∀ x : ℝ, 1 ≤ x → 21.75 ≤ L x → H x / (210*L x) < ((hits x).card:ℝ) :=
  Finish.large hR hA hD hF (fun _ _ _ hv => Early.result hR hA hD hv) hrows

end Ptwo
