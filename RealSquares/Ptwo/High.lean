import Ptwo.HighGrid
import Ptwo.HighCert

/-! All scenes in the high-mark table. -/
namespace Ptwo.High

theorem results (hrs : Rosser23) (hax : AxlerProduct) (hR : Full.RamareAkhilesh) :
    ∀ s ∈ scenes, Result s :=
  fun _ hs ↦ result_of_accepted hrs hax hR (checked _ hs)

end Ptwo.High
