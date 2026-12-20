import Ptwo.HighData

/-! Each candidate is reduced via the kernel including the full inner sum. -/
namespace Ptwo.High

set_option maxRecDepth 10000
set_option maxHeartbeats 10000000

theorem accepted006 : Accepted ⟨40000,41667,170000,174147,42,1560000⟩ :=
  ⟨⟨20000000000,0,12,24,20⟩, by decide +kernel⟩

theorem accepted007 : Accepted ⟨38461,40000,170000,174147,42,1560000⟩ :=
  ⟨⟨20000000000,0,19,32,32⟩, by decide +kernel⟩

end Ptwo.High
