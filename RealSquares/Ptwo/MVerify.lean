import Ptwo.MTable

/-! Certify the simultaneous equations for the integrated row kernel.
All arithmetic checked by kernel reduction on concrete integers. -/
namespace Ptwo.MTable
def A (i k : Nat) : Int :=
  if k < 6 then (val (raw i) k : Int) - bias else 0

def D (i k : Nat) : Int :=
  let n := (DickTable.val (DickTable.raw i) k : Int)
  if k == 2 || k == 4 then -n else n

def delayedM (i k : Nat) : Int := if i < 512 then 0 else A (i-512) k
def delayedD (i k : Nat) : Int := if i < 512 then 0 else D (i-512) k

def R (i k : Nat) : Int :=
  4*i*((k:Int)+1)*A i (k+1) + (4*(k:Int)-6)*A i k +
    4*delayedM i k + 4*delayedD i k - D (i-32) k

def atOne (i : Nat) := A i 0 + A i 1 + A i 2 + A i 3 + A i 4 + A i 5

def check (i : Nat) : Bool :=
  if i < 32 then
    (A i 0 == 0) && (A i 1 == 0) && (A i 2 == 0) &&
      (A i 3 == 0) && (A i 4 == 0) && (A i 5 == 0)
  else
    (A i 0 == atOne (i-1)) &&
    decide ((R i 0).natAbs + (R i 1).natAbs + (R i 2).natAbs + (R i 3).natAbs +
       (R i 4).natAbs + (R i 5).natAbs ≤ 31000000)

set_option maxHeartbeats 0 in
theorem certified : checkTree check 0 12 = true := by decide +kernel

theorem ok {i : Nat} (hi : i < 4096) : check i = true := check_all certified hi
end Ptwo.MTable
