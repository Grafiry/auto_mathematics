import Ptwo.HighData

/-! Each candidate is reduced via the kernel including the full inner sum. -/
namespace Ptwo.High

set_option maxRecDepth 10000
set_option maxHeartbeats 10000000

theorem accepted011 : Accepted ⟨27777,31250,140000,142122,67,1690000⟩ :=
  ⟨⟨20000000000,0,9,20,14⟩, by decide +kernel⟩

theorem accepted012 : Accepted ⟨25000,27778,140000,142122,67,1690000⟩ :=
  ⟨⟨20000000000,0,15,28,26⟩, by decide +kernel⟩

end Ptwo.High
