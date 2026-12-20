import Ptwo.HighData

/-! Each candidate is reduced via the kernel including the full inner sum. -/
namespace Ptwo.High

set_option maxRecDepth 10000
set_option maxHeartbeats 10000000

theorem accepted036 : Accepted ⟨7194,7353,49000,49069,720,1950500⟩ :=
  ⟨⟨20000000000,0,64,50,142⟩, by decide +kernel⟩

theorem accepted037 : Accepted ⟨7042,7195,49000,49069,720,1950500⟩ :=
  ⟨⟨7195000000,7337850000,88,58,210⟩, by decide +kernel⟩

theorem accepted038 : Accepted ⟨6896,7043,49000,49069,720,1950500⟩ :=
  ⟨⟨7043000000,7394090000,88,58,210⟩, by decide +kernel⟩

theorem accepted039 : Accepted ⟨6756,6897,49000,49069,720,1950500⟩ :=
  ⟨⟨6897000000,7448110000,88,58,210⟩, by decide +kernel⟩

end Ptwo.High
