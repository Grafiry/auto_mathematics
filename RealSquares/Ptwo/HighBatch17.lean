import Ptwo.HighData

/-! Each candidate is reduced via the kernel including the full inner sum. -/
namespace Ptwo.High

set_option maxRecDepth 10000
set_option maxHeartbeats 10000000

theorem accepted066 : Accepted ⟨2439,2858,40000,40001,1000000,1957000⟩ :=
  ⟨⟨5775089600,8942540000,32,42,68⟩, by decide +kernel⟩

theorem accepted067 : Accepted ⟨2127,2440,40000,40001,1000000,1957000⟩ :=
  ⟨⟨5661728000,9097200000,22,36,42⟩, by decide +kernel⟩

theorem accepted068 : Accepted ⟨1886,2128,40000,40001,1000000,1957000⟩ :=
  ⟨⟨5598393600,9212640000,19,32,32⟩, by decide +kernel⟩

theorem accepted069 : Accepted ⟨1694,1887,40000,40001,1000000,1957000⟩ :=
  ⟨⟨5530624400,9301810000,19,32,32⟩, by decide +kernel⟩

theorem accepted070 : Accepted ⟨1666,1695,40000,40001,1000000,1957000⟩ :=
  ⟨⟨5476634000,9372850000,15,28,26⟩, by decide +kernel⟩

end Ptwo.High
