import Ptwo.SmallWideCalc

/-! The first eleven numerical budgets. Subsequent rows use the analytic branch. -/

namespace Ptwo.SmallWide

set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

theorem group00 : check 22500000 188084 29000 = true := by decide +kernel
theorem group01 : check 24000000 187358 29000 = true := by decide +kernel
theorem group02 : check 26000000 174147 18500 = true := by decide +kernel
theorem group03 : check 32000000 168174 15500 = true := by decide +kernel
theorem group04 : check 40000000 142122 4500 = true := by decide +kernel
theorem group05 : check 56000000 116494 800 = true := by decide +kernel
theorem group06 : check 75000000 89755 150 = true := by decide +kernel
theorem group07 : check 96000000 71413 110 = true := by decide +kernel
theorem group08 : check 112000000 59237 110 = true := by decide +kernel
theorem group09 : check 124000000 55131 110 = true := by decide +kernel
theorem group10 : check 136000000 52092 110 = true := by decide +kernel
theorem group11 : check 148000000 49069 30 = true := by decide +kernel
theorem group12 : check 160000000 48044 30 = true := by decide +kernel
theorem group13 : check 180000000 46032 30 = true := by decide +kernel
theorem group14 : check 210000000 44018 30 = true := by decide +kernel
theorem group15 : check 260000000 41009 30 = true := by decide +kernel
theorem group16 : check 350000000 40002 30 = true := by decide +kernel
theorem group17 : check 600000000 40001 30 = true := by decide +kernel
theorem group18 : check 0 40001 30 = true := by decide +kernel

end Ptwo.SmallWide
