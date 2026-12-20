import Ptwo.HighData

/-! Each candidate is reduced via the kernel including the full inner sum. -/
namespace Ptwo.High

set_option maxRecDepth 10000
set_option maxHeartbeats 10000000

theorem accepted060 : Accepted ⟨3636,3847,40000,40002,30000,1962000⟩ :=
  ⟨⟨6043306400,8576610000,44,48,102⟩, by decide +kernel⟩

theorem accepted061 : Accepted ⟨3448,3637,40000,40002,30000,1962000⟩ :=
  ⟨⟨5986354400,8654310000,38,44,84⟩, by decide +kernel⟩

theorem accepted062 : Accepted ⟨3278,3449,40000,40002,30000,1962000⟩ :=
  ⟨⟨5935368800,8723870000,32,42,68⟩, by decide +kernel⟩

theorem accepted063 : Accepted ⟨3125,3279,40000,40002,30000,1962000⟩ :=
  ⟨⟨5889264800,8786770000,26,40,54⟩, by decide +kernel⟩

theorem accepted064 : Accepted ⟨2985,3125,40000,40002,30000,1962000⟩ :=
  ⟨⟨5847500000,8843750000,26,40,54⟩, by decide +kernel⟩

theorem accepted065 : Accepted ⟨2857,2986,40000,40002,30000,1962000⟩ :=
  ⟨⟨5809803200,8895180000,22,36,42⟩, by decide +kernel⟩

end Ptwo.High
