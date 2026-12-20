import Ptwo.DickEstimate

/-! Scale-free evaluations at rational grid points, with exact natural
arithmetic and an explicit one-sided tolerance. -/
namespace Ptwo.DickTable

def plusPart (r a b : ℕ) :=
  val r 0*b^5 + val r 1*a*b^4 + val r 3*a^3*b^2 + val r 5*a^5
def minusPart (r a b : ℕ) := val r 2*a^2*b^3 + val r 4*a^4*b

def pieces (i a b : ℕ) :=
  let r := raw i
  (plusPart r a b - minusPart r a b) / (b^4 * 2^58)

def mid (t r : ℕ) := pieces (512*r/t) (512*r%t) t
def slack (t : ℕ) := 3*t/50000000+2

def lo (t r : ℕ) :=
  if r ≤ t then r else if 16*t ≤ r then (17810723*t)/10000000 else mid t r - slack t
def hi (t r : ℕ) :=
  if r ≤ t then r else if 16*t ≤ r then (17810725*t)/10000000+1 else mid t r + slack t

noncomputable section
open Set
variable {ρ : ℝ → ℝ} (h : Dickman ρ)
include h

theorem beyond {x : ℝ} (hx : 16 ≤ x) : 1.7810723 ≤ cumulative ρ x ∧ cumulative ρ x ≤ 1.7810725 := by
  have hb := enclosure h (i:=8191) (t:=1) (by decide) (by simp)
  have hP : 1.7810724 ≤ poly (raw 8191) 1 / 2^58 := by
    have hv : 17810724 * (2^58:ℕ) +
          10000000*(val (raw 8191) 2 + val (raw 8191) 4) ≤
        10000000*(val (raw 8191) 0 + val (raw 8191) 1 +
          val (raw 8191) 3 + val (raw 8191) 5) := by decide +kernel
    have hc := Nat.cast_le (α:=ℝ) |>.mpr hv
    push_cast at hc
    unfold poly c
    linarith only [hc]
  rw [show (((8191:ℕ):ℝ)+1)/512 = 16 by norm_num] at hb
  exact ⟨le_trans (by linarith only [hP,(abs_le.mp hb).1]) (h.jmono hx),
    (h.jcap _).trans (eg_bounds.2.le.trans (by norm_num))⟩

omit h in
private lemma cast_parts (i a b : ℕ) (hb : 0 < b) :
    (poly (raw i) ((a:ℝ)/b) / 2^58)*b*((b:ℝ)^4*2^58) =
      (plusPart (raw i) a b:ℝ) - minusPart (raw i) a b := by
  unfold poly c plusPart minusPart
  push_cast
  field_simp
  ring

omit h in
private lemma pieces_floor {i a b : ℕ} (hb : 0 < b)
    (hp : 0 ≤ poly (raw i) ((a:ℝ)/b) / 2^58) :
    let W := (poly (raw i) ((a:ℝ)/b) / 2^58)*b
    (pieces i a b:ℝ) ≤ W ∧ W ≤ pieces i a b + 1 := by
  intro W
  have he := cast_parts i a b hb
  have hv : 0 < (b:ℝ)^4*2^58 := by positivity
  have hl : minusPart (raw i) a b ≤ plusPart (raw i) a b :=
    Nat.cast_le (α:=ℝ) |>.mp (sub_nonneg.mp (he ▸ mul_nonneg
      (mul_nonneg hp (Nat.cast_nonneg _)) hv.le))
  let m := plusPart (raw i) a b - minusPart (raw i) a b
  let n := b^4*2^58
  have h₁ : m / n * n ≤ m := Nat.div_mul_le_self _ _
  have h₂ : m ≤ (m / n + 1) * n :=
    (Nat.lt_mul_div_succ m (show 0 < n by unfold n; positivity)).le.trans_eq (mul_comm _ _)
  have he' : W*((b:ℝ)^4*2^58) = (m:ℝ) := he.trans (Nat.cast_sub hl).symm
  constructor
  · apply le_of_mul_le_mul_right _ hv
    rw [he']
    change ((m/n:ℕ):ℝ)*_ ≤ _
    unfold n at *
    exact_mod_cast h₁
  · apply le_of_mul_le_mul_right _ hv
    rw [he']
    change _ ≤ (((m/n:ℕ):ℝ)+1)*_
    unfold n at *
    exact_mod_cast h₂

lemma eval_mid {t r : ℕ} (ht : 0 < t) (hr : t < r) (hu : r < 16*t) :
    |F (cumulative ρ) t r - mid t r| ≤ (slack t:ℝ) := by
  let i := 512*r/t
  let a := 512*r%t
  have ht' : 0 < (t:ℝ) := by exact_mod_cast ht
  have hi : i < 8192 := (Nat.div_lt_iff_lt_mul ht).mpr (by omega)
  have h₀ : (a:ℝ)/t ∈ Icc (0:ℝ) 1 :=
    ⟨by positivity, (div_le_one ht').mpr (by exact_mod_cast (Nat.mod_lt (512*r) ht).le)⟩
  have hx : ((i:ℝ)+ (a:ℝ)/t)/512 = (r:ℝ)/t := by
    have hh : (a:ℝ) + t*(i:ℝ) = 512*r := by
      exact_mod_cast Nat.mod_add_div (512*r) t
    field_simp
    linarith only [hh]
  have hr' : 1 ≤ (r:ℝ)/t := (one_le_div ht').mpr (by exact_mod_cast hr.le)
  have he := enclosure h hi h₀
  rw [hx,abs_sub_le_iff] at he
  have hc : 1 ≤ cumulative ρ ((r:ℝ)/t) :=
    (h.jone zero_le_one le_rfl).symm.trans_le (h.jmono hr')
  obtain ⟨h₁,h₂⟩ := pieces_floor (i:=i) (a:=a) ht (by linarith only [he.1,hc])
  have hs : 0.00000006*(t:ℝ)+1 ≤ slack t := by
    have hm : 3*t < 50000000*(3*t/50000000+1) := Nat.lt_mul_div_succ _ (by decide)
    have hm' : 3*(t:ℝ) < 50000000*(((3*t/50000000:ℕ):ℝ)+1) := by exact_mod_cast hm
    rw [slack,Nat.cast_add,Nat.cast_ofNat]
    linarith only [hm']
  change |(t:ℝ)*cumulative ρ ((r:ℝ)/t) - (pieces i a t:ℝ)| ≤ _
  rw [abs_sub_le_iff]
  constructor <;> linarith only [h₁,h₂,hs,mul_le_mul_of_nonneg_right he.1 ht'.le,
    mul_le_mul_of_nonneg_right he.2 ht'.le]

end
end Ptwo.DickTable
