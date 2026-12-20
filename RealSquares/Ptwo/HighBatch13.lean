import Ptwo.HighData

/-! Each candidate is reduced via the kernel including the full inner sum. -/
namespace Ptwo.High

set_option maxRecDepth 10000
set_option maxHeartbeats 10000000

theorem accepted044 : Accepted ⟨6097,6250,46000,46032,1450,1958300⟩ :=
  ⟨⟨6632500000,7687500000,64,50,142⟩, by decide +kernel⟩

theorem accepted045 : Accepted ⟨5952,6098,46000,46032,1450,1958300⟩ :=
  ⟨⟨6592797600,7743740000,64,50,142⟩, by decide +kernel⟩

theorem accepted046 : Accepted ⟨5813,5953,46000,46032,1450,1958300⟩ :=
  ⟨⟨6554923600,7797390000,64,50,142⟩, by decide +kernel⟩

theorem accepted047 : Accepted ⟨5681,5814,46000,46032,1450,1958300⟩ :=
  ⟨⟨6518616800,7848820000,64,50,142⟩, by decide +kernel⟩

theorem accepted048 : Accepted ⟨5555,5682,46000,46032,1450,1958300⟩ :=
  ⟨⟨6484138400,7897660000,64,50,142⟩, by decide +kernel⟩

end Ptwo.High
