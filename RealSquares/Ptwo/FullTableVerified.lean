import Ptwo.FullTableCalc

/-! Direct kernel checks. No native evaluator or external witness file. -/

namespace Ptwo.Full.Table

set_option maxRecDepth 100000
set_option maxHeartbeats 50000000

theorem fine_verified : audit 64 6 64 4095 1 0 init = true := by decide +kernel

theorem coarse_verified : audit 1 0 64 32767 1 0 init = true := by decide +kernel

end Ptwo.Full.Table
