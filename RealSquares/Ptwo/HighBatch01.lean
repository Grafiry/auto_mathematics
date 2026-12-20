import Ptwo.HighData

/-! Each candidate is reduced via the kernel including the full inner sum. -/
namespace Ptwo.High

set_option maxRecDepth 10000
set_option maxHeartbeats 10000000

theorem accepted003 : Accepted ⟨43478,44445,183000,187358,43,1530000⟩ :=
  ⟨⟨20000000000,0,12,24,20⟩, by decide +kernel⟩

theorem accepted004 : Accepted ⟨42553,43479,183000,187358,43,1530000⟩ :=
  ⟨⟨20000000000,0,15,28,26⟩, by decide +kernel⟩

theorem accepted005 : Accepted ⟨41666,42554,183000,187358,43,1530000⟩ :=
  ⟨⟨20000000000,0,22,36,42⟩, by decide +kernel⟩

end Ptwo.High
