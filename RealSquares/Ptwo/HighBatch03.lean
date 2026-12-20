import Ptwo.HighData

/-! Each candidate is reduced via the kernel including the full inner sum. -/
namespace Ptwo.High

set_option maxRecDepth 10000
set_option maxHeartbeats 10000000

theorem accepted008 : Accepted ⟨35714,38462,165000,168174,53,1615000⟩ :=
  ⟨⟨20000000000,0,9,20,14⟩, by decide +kernel⟩

theorem accepted009 : Accepted ⟨33333,35715,165000,168174,53,1615000⟩ :=
  ⟨⟨20000000000,0,9,20,14⟩, by decide +kernel⟩

theorem accepted010 : Accepted ⟨31250,33334,165000,168174,53,1615000⟩ :=
  ⟨⟨20000000000,0,44,48,102⟩, by decide +kernel⟩

end Ptwo.High
