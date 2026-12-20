import Ptwo.HighData

/-! Each candidate is reduced via the kernel including the full inner sum. -/
namespace Ptwo.High

set_option maxRecDepth 10000
set_option maxHeartbeats 10000000

theorem accepted049 : Accepted ⟨5405,5556,44000,44018,2500,1962000⟩ :=
  ⟨⟨6451227200,7944280000,52,50,116⟩, by decide +kernel⟩

theorem accepted050 : Accepted ⟨5263,5406,44000,44018,2500,1962000⟩ :=
  ⟨⟨6466107200,7999780000,74,56,174⟩, by decide +kernel⟩

theorem accepted051 : Accepted ⟨5128,5264,44000,44018,2500,1962000⟩ :=
  ⟨⟨6427596800,8052320000,74,56,174⟩, by decide +kernel⟩

theorem accepted052 : Accepted ⟨5000,5129,44000,44018,2500,1962000⟩ :=
  ⟨⟨6390984800,8102270000,64,50,142⟩, by decide +kernel⟩

theorem accepted053 : Accepted ⟨4878,5000,44000,44018,2500,1962000⟩ :=
  ⟨⟨6356000000,8150000000,64,50,142⟩, by decide +kernel⟩

theorem accepted054 : Accepted ⟨4761,4879,44000,44018,2500,1962000⟩ :=
  ⟨⟨6323184800,8194770000,52,50,116⟩, by decide +kernel⟩

end Ptwo.High
