import Ptwo.HighData

/-! Each candidate is reduced via the kernel including the full inner sum. -/
namespace Ptwo.High

set_option maxRecDepth 10000
set_option maxHeartbeats 10000000

theorem accepted000 : Accepted ⟨45454,45978,183000,188084,37,1510000⟩ :=
  ⟨⟨20000000000,0,15,28,26⟩, by decide +kernel⟩

theorem accepted001 : Accepted ⟨44943,45455,183000,188084,37,1510000⟩ :=
  ⟨⟨20000000000,0,19,32,32⟩, by decide +kernel⟩

theorem accepted002 : Accepted ⟨44444,44944,183000,188084,37,1510000⟩ :=
  ⟨⟨20000000000,0,32,42,68⟩, by decide +kernel⟩

end Ptwo.High
