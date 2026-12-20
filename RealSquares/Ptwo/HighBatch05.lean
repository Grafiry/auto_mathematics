import Ptwo.HighData

/-! Each candidate is reduced via the kernel including the full inner sum. -/
namespace Ptwo.High

set_option maxRecDepth 10000
set_option maxHeartbeats 10000000

theorem accepted013 : Accepted ⟨22727,25000,115000,116494,78,1769000⟩ :=
  ⟨⟨20000000000,0,6,16,10⟩, by decide +kernel⟩

theorem accepted014 : Accepted ⟨20833,22728,115000,116494,78,1769000⟩ :=
  ⟨⟨20000000000,0,9,20,14⟩, by decide +kernel⟩

theorem accepted015 : Accepted ⟨19230,20834,115000,116494,78,1769000⟩ :=
  ⟨⟨20000000000,0,12,24,20⟩, by decide +kernel⟩

theorem accepted016 : Accepted ⟨17857,19231,115000,116494,78,1769000⟩ :=
  ⟨⟨20000000000,0,22,36,42⟩, by decide +kernel⟩

end Ptwo.High
