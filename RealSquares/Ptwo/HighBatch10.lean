import Ptwo.HighData

/-! Each candidate is reduced via the kernel including the full inner sum. -/
namespace Ptwo.High

set_option maxRecDepth 10000
set_option maxHeartbeats 10000000

theorem accepted032 : Accepted ⟨7874,8065,52000,52092,570,1943000⟩ :=
  ⟨⟨20000000000,0,26,40,54⟩, by decide +kernel⟩

theorem accepted033 : Accepted ⟨7692,7875,52000,52092,570,1943000⟩ :=
  ⟨⟨20000000000,0,38,44,84⟩, by decide +kernel⟩

theorem accepted034 : Accepted ⟨7518,7693,52000,52092,570,1943000⟩ :=
  ⟨⟨20000000000,0,52,50,116⟩, by decide +kernel⟩

theorem accepted035 : Accepted ⟨7352,7519,52000,52092,570,1943000⟩ :=
  ⟨⟨20000000000,0,88,58,210⟩, by decide +kernel⟩

end Ptwo.High
