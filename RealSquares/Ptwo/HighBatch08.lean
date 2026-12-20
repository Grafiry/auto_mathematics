import Ptwo.HighData

/-! Each candidate is reduced via the kernel including the full inner sum. -/
namespace Ptwo.High

set_option maxRecDepth 10000
set_option maxHeartbeats 10000000

theorem accepted025 : Accepted ⟨9900,10417,59000,59237,250,1917000⟩ :=
  ⟨⟨20000000000,0,19,32,32⟩, by decide +kernel⟩

theorem accepted026 : Accepted ⟨9433,9901,59000,59237,250,1917000⟩ :=
  ⟨⟨20000000000,0,22,36,42⟩, by decide +kernel⟩

theorem accepted027 : Accepted ⟨9009,9434,59000,59237,250,1917000⟩ :=
  ⟨⟨20000000000,0,32,42,68⟩, by decide +kernel⟩

theorem accepted028 : Accepted ⟨8928,9010,59000,59237,250,1917000⟩ :=
  ⟨⟨20000000000,0,32,42,68⟩, by decide +kernel⟩

end Ptwo.High
