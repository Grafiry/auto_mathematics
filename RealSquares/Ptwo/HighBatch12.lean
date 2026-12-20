import Ptwo.HighData

/-! Each candidate is reduced via the kernel including the full inner sum. -/
namespace Ptwo.High

set_option maxRecDepth 10000
set_option maxHeartbeats 10000000

theorem accepted040 : Accepted ⟨6622,6757,48000,48044,1100,1953500⟩ :=
  ⟨⟨6764928400,7499910000,64,50,142⟩, by decide +kernel⟩

theorem accepted041 : Accepted ⟨6493,6623,48000,48044,1100,1953500⟩ :=
  ⟨⟨6729927600,7549490000,74,56,174⟩, by decide +kernel⟩

theorem accepted042 : Accepted ⟨6369,6494,48000,48044,1100,1953500⟩ :=
  ⟨⟨6696232800,7597220000,74,56,174⟩, by decide +kernel⟩

theorem accepted043 : Accepted ⟨6250,6370,48000,48044,1100,1953500⟩ :=
  ⟨⟨6663844000,7643100000,74,56,174⟩, by decide +kernel⟩

end Ptwo.High
