import Ptwo.HighData

/-! Each candidate is reduced via the kernel including the full inner sum. -/
namespace Ptwo.High

set_option maxRecDepth 10000
set_option maxHeartbeats 10000000

theorem accepted029 : Accepted ⟨8620,8929,55000,55131,424,1931500⟩ :=
  ⟨⟨20000000000,0,22,36,42⟩, by decide +kernel⟩

theorem accepted030 : Accepted ⟨8333,8621,55000,55131,424,1931500⟩ :=
  ⟨⟨20000000000,0,32,42,68⟩, by decide +kernel⟩

theorem accepted031 : Accepted ⟨8064,8334,55000,55131,424,1931500⟩ :=
  ⟨⟨20000000000,0,52,50,116⟩, by decide +kernel⟩

end Ptwo.High
