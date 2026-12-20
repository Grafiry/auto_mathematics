import Ptwo.ChooseCalc

/-! Scalar checks for the nineteen reference groups. The mesh lengths
may change without affecting the proof, provided both remain positive. -/

namespace Ptwo.Choose
open Early.Calc

def v00 : Run := ⟨217500000000,5264381008,1830000000,1880840000,37,180,110⟩
theorem group00 : check v00 22500000 = true := by decide +kernel
def v01 : Run := ⟨225000000000,5247853429,1830000000,1873580000,43,160,90⟩
theorem group01 : check v01 24000000 = true := by decide +kernel
def v02 : Run := ⟨240000000000,5228783146,1700000000,1741470000,42,90,48⟩
theorem group02 : check v02 26000000 = true := by decide +kernel
def v03 : Run := ⟨260000000000,5185875010,1650000000,1681740000,53,128,80⟩
theorem group03 : check v03 32000000 = true := by decide +kernel
def v04 : Run := ⟨320000000000,5148687958,1400000000,1421220000,67,100,50⟩
theorem group04 : check v04 40000000 = true := by decide +kernel
def v05 : Run := ⟨400000000000,5106188470,1150000000,1164940000,78,160,85⟩
theorem group05 : check v05 56000000 = true := by decide +kernel
def v06 : Run := ⟨560000000000,5079272127,890000000,897550000,119,192,100⟩
theorem group06 : check v06 75000000 = true := by decide +kernel
def v07 : Run := ⟨750000000000,5061918169,710000000,714130000,173,224,125⟩
theorem group07 : check v07 96000000 = true := by decide +kernel
def v08 : Run := ⟨960000000000,5053064110,590000000,592370000,250,286,160⟩
theorem group08 : check v08 112000000 = true := by decide +kernel
def v09 : Run := ⟨1120000000000,5047923042,550000000,551310000,424,310,170⟩
theorem group09 : check v09 124000000 = true := by decide +kernel
def v10 : Run := ⟨1240000000000,5043689223,520000000,520920000,570,480,224⟩
theorem group10 : check v10 136000000 = true := by decide +kernel
def v11 : Run := ⟨1360000000000,5040141968,490000000,490690000,720,510,250⟩
theorem group11 : check v11 148000000 = true := by decide +kernel
def v12 : Run := ⟨1480000000000,5037126802,480000000,480440000,1100,510,250⟩
theorem group12 : check v12 160000000 = true := by decide +kernel
def v13 : Run := ⟨1600000000000,5032994907,460000000,460320000,1450,560,270⟩
theorem group13 : check v13 180000000 = true := by decide +kernel
def v14 : Run := ⟨1800000000000,5028272742,440000000,440180000,2500,510,248⟩
theorem group14 : check v14 210000000 = true := by decide +kernel
def v15 : Run := ⟨2100000000000,5022824089,410000000,410090000,4900,460,220⟩
theorem group15 : check v15 260000000 = true := by decide +kernel
def v16 : Run := ⟨2600000000000,5016939545,400000000,400020000,30000,310,146⟩
theorem group16 : check v16 350000000 = true := by decide +kernel
def v17 : Run := ⟨3500000000000,5009856297,400000000,400010000,1000000,250,128⟩
theorem group17 : check v17 600000000 = true := by decide +kernel
def v18 : Run := ⟨6000000000000,4999939750,400000000,400010000,1000000,290,142⟩
theorem group18 : check v18 0 = true := by decide +kernel

end Ptwo.Choose
