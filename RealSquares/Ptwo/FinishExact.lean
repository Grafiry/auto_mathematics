import Ptwo.FinishData
import Ptwo.EarlyBatch00
import Ptwo.EarlyBatch01
import Ptwo.EarlyBatch02
import Ptwo.EarlyBatch03
import Ptwo.EarlyBatch04
import Ptwo.EarlyBatch05
import Ptwo.EarlyBatch06
import Ptwo.EarlyBatch07
import Ptwo.EarlyBatch08
import Ptwo.EarlyBatch09
import Ptwo.EarlyBatch10
import Ptwo.EarlyBatch11
import Ptwo.EarlyBatch12
import Ptwo.EarlyBatch13
import Ptwo.EarlyBatch14
import Ptwo.EarlyBatch15
import Ptwo.EarlyBatch16
import Ptwo.EarlyBatch17
import Ptwo.EarlyBatch18

/-! The nineteen independently proved exact earlier-prime bills. -/
namespace Ptwo.Finish
open Early.Checked

theorem exactRows : ExactRows := by
  unfold ExactRows
  refine ⟨?_,?_⟩
  · rw [Exact,show row00.run = run00 from rfl]
    exact run00_exact
  refine ⟨?_,?_⟩
  · rw [Exact,show row01.run = run01 from rfl]
    exact run01_exact
  refine ⟨?_,?_⟩
  · rw [Exact,show row02.run = run02 from rfl]
    exact run02_exact
  refine ⟨?_,?_⟩
  · rw [Exact,show row03.run = run03 from rfl]
    exact run03_exact
  refine ⟨?_,?_⟩
  · rw [Exact,show row04.run = run04 from rfl]
    exact run04_exact
  refine ⟨?_,?_⟩
  · rw [Exact,show row05.run = run05 from rfl]
    exact run05_exact
  refine ⟨?_,?_⟩
  · rw [Exact,show row06.run = run06 from rfl]
    exact run06_exact
  refine ⟨?_,?_⟩
  · rw [Exact,show row07.run = run07 from rfl]
    exact run07_exact
  refine ⟨?_,?_⟩
  · rw [Exact,show row08.run = run08 from rfl]
    exact run08_exact
  refine ⟨?_,?_⟩
  · rw [Exact,show row09.run = run09 from rfl]
    exact run09_exact
  refine ⟨?_,?_⟩
  · rw [Exact,show row10.run = run10 from rfl]
    exact run10_exact
  refine ⟨?_,?_⟩
  · rw [Exact,show row11.run = run11 from rfl]
    exact run11_exact
  refine ⟨?_,?_⟩
  · rw [Exact,show row12.run = run12 from rfl]
    exact run12_exact
  refine ⟨?_,?_⟩
  · rw [Exact,show row13.run = run13 from rfl]
    exact run13_exact
  refine ⟨?_,?_⟩
  · rw [Exact,show row14.run = run14 from rfl]
    exact run14_exact
  refine ⟨?_,?_⟩
  · rw [Exact,show row15.run = run15 from rfl]
    exact run15_exact
  refine ⟨?_,?_⟩
  · rw [Exact,show row16.run = run16 from rfl]
    exact run16_exact
  refine ⟨?_,?_⟩
  · rw [Exact,show row17.run = run17 from rfl]
    exact run17_exact
  rw [Exact,show row18.run = run18 from rfl]
  exact run18_exact

end Ptwo.Finish
