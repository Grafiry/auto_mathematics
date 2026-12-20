import Ptwo.HighData

/-! Each candidate is reduced via the kernel including the full inner sum. -/
namespace Ptwo.High

set_option maxRecDepth 10000
set_option maxHeartbeats 10000000

theorem accepted071 : Accepted ⟨0,1667,40000,40001,1000000,1958000⟩ :=
  ⟨⟨5468760400,9383210000,38,44,84⟩, by decide +kernel⟩

end Ptwo.High
