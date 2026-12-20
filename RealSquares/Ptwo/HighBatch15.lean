import Ptwo.HighData

/-! Each candidate is reduced via the kernel including the full inner sum. -/
namespace Ptwo.High

set_option maxRecDepth 10000
set_option maxHeartbeats 10000000

theorem accepted055 : Accepted ⟨4545,4762,41000,41009,4900,1966000⟩ :=
  ⟨⟨6291454400,8238060000,64,50,142⟩, by decide +kernel⟩

theorem accepted056 : Accepted ⟨4347,4546,41000,41009,4900,1966000⟩ :=
  ⟨⟨6232875200,8317980000,52,50,116⟩, by decide +kernel⟩

theorem accepted057 : Accepted ⟨4166,4348,41000,41009,4900,1966000⟩ :=
  ⟨⟨6179177600,8391240000,44,48,102⟩, by decide +kernel⟩

theorem accepted058 : Accepted ⟨4000,4167,41000,41009,4900,1966000⟩ :=
  ⟨⟨6130090400,8458210000,38,44,84⟩, by decide +kernel⟩

theorem accepted059 : Accepted ⟨3846,4000,41000,41009,4900,1966000⟩ :=
  ⟨⟨6084800000,8520000000,32,42,68⟩, by decide +kernel⟩

end Ptwo.High
