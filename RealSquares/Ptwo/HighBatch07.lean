import Ptwo.HighData

/-! Each candidate is reduced via the kernel including the full inner sum. -/
namespace Ptwo.High

set_option maxRecDepth 10000
set_option maxHeartbeats 10000000

theorem accepted021 : Accepted ⟨12345,13334,71000,71413,173,1885000⟩ :=
  ⟨⟨20000000000,0,12,24,20⟩, by decide +kernel⟩

theorem accepted022 : Accepted ⟨11494,12346,71000,71413,173,1885000⟩ :=
  ⟨⟨20000000000,0,15,28,26⟩, by decide +kernel⟩

theorem accepted023 : Accepted ⟨10752,11495,71000,71413,173,1885000⟩ :=
  ⟨⟨20000000000,0,26,40,54⟩, by decide +kernel⟩

theorem accepted024 : Accepted ⟨10416,10753,71000,71413,173,1885000⟩ :=
  ⟨⟨20000000000,0,32,42,68⟩, by decide +kernel⟩

end Ptwo.High
