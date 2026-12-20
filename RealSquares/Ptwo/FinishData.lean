import Ptwo.FinishDefs
import Ptwo.SmallWideVerified

/-! Integer rows transcribed from the charge and slot tables. -/
namespace Ptwo.Finish

def row00 : Row :=
  ⟨⟨217500000000,5264381008,1830000000,1880840000,37,180,110⟩, 22500000, 188084, 29000, 1510000, 3126892728, 6210060288⟩
def row01 : Row :=
  ⟨⟨225000000000,5247853429,1830000000,1873580000,43,160,90⟩, 24000000, 187358, 29000, 1530000, 3101687921, 6248726528⟩
def row02 : Row :=
  ⟨⟨240000000000,5228783146,1700000000,1741470000,42,90,48⟩, 26000000, 174147, 18500, 1560000, 3356826615, 6979977216⟩
def row03 : Row :=
  ⟨⟨260000000000,5185875010,1650000000,1681740000,53,128,80⟩, 32000000, 168174, 15500, 1615000, 3390395480, 7328956416⟩
def row04 : Row :=
  ⟨⟨320000000000,5148687958,1400000000,1421220000,67,100,50⟩, 40000000, 142122, 4500, 1690000, 3817698638, 9012051968⟩
def row05 : Row :=
  ⟨⟨400000000000,5106188470,1150000000,1164940000,78,160,85⟩, 56000000, 116494, 800, 1769000, 4349557270, 11000479744⟩
def row06 : Row :=
  ⟨⟨560000000000,5079272127,890000000,897550000,119,192,100⟩, 75000000, 89755, 150, 1838000, 5159217591, 13608026112⟩
def row07 : Row :=
  ⟨⟨750000000000,5061918169,710000000,714130000,173,224,125⟩, 96000000, 71413, 110, 1885000, 6003637707, 15893987328⟩
def row08 : Row :=
  ⟨⟨960000000000,5053064110,590000000,592370000,250,286,160⟩, 112000000, 59237, 110, 1917000, 6744404828, 17763270656⟩
def row09 : Row :=
  ⟨⟨1120000000000,5047923042,550000000,551310000,424,310,170⟩, 124000000, 55131, 110, 1931500, 7018093410, 18481610752⟩
def row10 : Row :=
  ⟨⟨1240000000000,5043689223,520000000,520920000,570,480,224⟩, 136000000, 52092, 110, 1943000, 7224083590, 19048562688⟩
def row11 : Row :=
  ⟨⟨1360000000000,5040141968,490000000,490690000,720,510,250⟩, 148000000, 49069, 30, 1950500, 7490237736, 19646382080⟩
def row12 : Row :=
  ⟨⟨1480000000000,5037126802,480000000,480440000,1100,510,250⟩, 160000000, 48044, 30, 1953500, 7578150205, 19857539072⟩
def row13 : Row :=
  ⟨⟨1600000000000,5032994907,460000000,460320000,1450,560,270⟩, 180000000, 46032, 30, 1958300, 7772301387, 20285292544⟩
def row14 : Row :=
  ⟨⟨1800000000000,5028272742,440000000,440180000,2500,510,248⟩, 210000000, 44018, 30, 1962000, 7990877266, 20732706816⟩
def row15 : Row :=
  ⟨⟨2100000000000,5022824089,410000000,410090000,4900,460,220⟩, 260000000, 41009, 30, 1966000, 8345332623, 21440692224⟩
def row16 : Row :=
  ⟨⟨2600000000000,5016939545,400000000,400020000,30000,310,146⟩, 350000000, 40002, 30, 1962000, 8520347192, 21689335808⟩
def row17 : Row :=
  ⟨⟨3500000000000,5009856297,400000000,400010000,1000000,250,128⟩, 600000000, 40001, 30, 1957000, 8564927622, 21689532416⟩
def row18 : Row :=
  ⟨⟨6000000000000,4999939750,400000000,400010000,1000000,290,142⟩, 0, 40001, 30, 1958000, 8556658520, 21689532416⟩

def rows : List Row := [row00,row01,row02,row03,row04,row05,row06,row07,row08,row09,row10,row11,row12,row13,row14,row15,row16,row17,row18]

def ExactRows : Prop :=
  Exact row00 ∧
  Exact row01 ∧
  Exact row02 ∧
  Exact row03 ∧
  Exact row04 ∧
  Exact row05 ∧
  Exact row06 ∧
  Exact row07 ∧
  Exact row08 ∧
  Exact row09 ∧
  Exact row10 ∧
  Exact row11 ∧
  Exact row12 ∧
  Exact row13 ∧
  Exact row14 ∧
  Exact row15 ∧
  Exact row16 ∧
  Exact row17 ∧
  Exact row18

theorem exactByRow (h : ExactRows) : ∀ r ∈ rows, Exact r := by
  simpa only [rows,List.forall_mem_cons,List.not_mem_nil,false_implies,show (∀ _ : Row, True) ↔ True by simp,and_true,
    ExactRows] using h

theorem smallChecks : ∀ r ∈ rows, SmallWide.check r.upper r.massUpper r.extra = true := by
  simp only [rows,List.forall_mem_cons,List.not_mem_nil,false_implies,show (∀ _ : Row, True) ↔ True by simp,and_true]
  refine ⟨SmallWide.group00,?_⟩
  refine ⟨SmallWide.group01,?_⟩
  refine ⟨SmallWide.group02,?_⟩
  refine ⟨SmallWide.group03,?_⟩
  refine ⟨SmallWide.group04,?_⟩
  refine ⟨SmallWide.group05,?_⟩
  refine ⟨SmallWide.group06,?_⟩
  refine ⟨SmallWide.group07,?_⟩
  refine ⟨SmallWide.group08,?_⟩
  refine ⟨SmallWide.group09,?_⟩
  refine ⟨SmallWide.group10,?_⟩
  refine ⟨SmallWide.group11,?_⟩
  refine ⟨SmallWide.group12,?_⟩
  refine ⟨SmallWide.group13,?_⟩
  refine ⟨SmallWide.group14,?_⟩
  refine ⟨SmallWide.group15,?_⟩
  refine ⟨SmallWide.group16,?_⟩
  refine ⟨SmallWide.group17,?_⟩
  exact SmallWide.group18

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem allReady : rows.all ready = true := by decide +kernel

theorem covers : chain rows 217500000000 = true := by decide +kernel

end Ptwo.Finish
