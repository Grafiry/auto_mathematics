import Ptwo.DickTable

/-! The table is certified by low-degree residuals and matching endpoints.
Only kernel computation on naturals is used. -/
namespace Ptwo.DickTable

def close (x y : Nat) : Bool := decide (x ≤ y+32768) && decide (y ≤ x+32768)

def first (i r : Nat) : Bool :=
  (val r 0 == i*2^49) && (val r 1 == 2^49) && (val r 2 == 0) &&
    (val r 3 == 0) && (val r 4 == 0) && (val r 5 == 0)

def join (r b : Nat) : Bool :=
  val r 0 + val b 2 + val b 4 == val b 0 + val b 1 + val b 3 + val b 5

def residual (i r b : Nat) : Bool :=
  close (i*val r 1+val b 0) (val r 0) &&
  close (val b 1) (2*i*val r 2) &&
  close (3*i*val r 3) (val r 2 + val b 2) &&
  close (2*val r 3+val b 3) (4*i*val r 4) &&
  close (5*i*val r 5) (3*val r 4 + val b 4) &&
  decide (4*val r 5 + val b 5 ≤ 32768)

def check (i : Nat) : Bool :=
  let r := raw i
  if i < 512 then first i r else join r (raw (i-1)) && residual i r (raw (i-512))

set_option maxHeartbeats 0 in
theorem certified : checkTree check 0 13 = true := by decide +kernel

theorem ok {i : Nat} (hi : i < 8192) : check i = true := check_all certified hi
end Ptwo.DickTable
