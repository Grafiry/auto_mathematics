import Ptwo.HighData

/-! Each candidate is reduced via the kernel including the full inner sum. -/
namespace Ptwo.High

set_option maxRecDepth 10000
set_option maxHeartbeats 10000000

theorem accepted017 : Accepted ⟨16129,17858,89000,89755,119,1838000⟩ :=
  ⟨⟨20000000000,0,9,20,14⟩, by decide +kernel⟩

theorem accepted018 : Accepted ⟨14705,16130,89000,89755,119,1838000⟩ :=
  ⟨⟨20000000000,0,12,24,20⟩, by decide +kernel⟩

theorem accepted019 : Accepted ⟨13513,14706,89000,89755,119,1838000⟩ :=
  ⟨⟨20000000000,0,19,32,32⟩, by decide +kernel⟩

theorem accepted020 : Accepted ⟨13333,13514,89000,89755,119,1838000⟩ :=
  ⟨⟨20000000000,0,19,32,32⟩, by decide +kernel⟩

end Ptwo.High
