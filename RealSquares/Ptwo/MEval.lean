import Ptwo.MEstimate

/-! Natural-number evaluation of the row integral. -/
namespace Ptwo.MTable

def evalNum (r a b : ℕ) :=
  val r 0*b^5 + val r 1*a*b^4 + val r 2*a^2*b^3 + val r 3*a^3*b^2 +
  val r 4*a^4*b + val r 5*a^5

def offset (a b : ℕ) :=
  bias * (b^5+a*b^4+a^2*b^3+a^3*b^2+a^4*b+a^5)

def approx (t r : ℕ) :=
  let a := 512*r % t
  let w := raw (512*r/t)
  (evalNum w a t - offset a t) / (t^4*2^58)

def tol (t : ℕ) := 11*t/1000000+2

def lo (t r : ℕ) :=
  if 16*r ≤ t then 0 else if 8*t ≤ r then 267159*t/100000 else approx t r - tol t
def hi (t r : ℕ) :=
  if 16*r ≤ t then 0 else if 8*t ≤ r then 267161*t/100000+1 else approx t r + tol t

noncomputable section
open Set
variable {ρ : ℝ → ℝ} (h : Dickman ρ)

lemma cast_num (i a b : ℕ) (hb : 0 < b) :
    P i ((a:ℝ)/b)/2^58*b*((b:ℝ)^4*2^58) = (evalNum (raw i) a b:ℝ) - offset a b := by
  unfold P p evalNum offset
  simp only [A,show 0 < (6:ℕ) by decide,show 1 < (6:ℕ) by decide,show 2 < (6:ℕ) by decide,
    show 3 < (6:ℕ) by decide,show 4 < (6:ℕ) by decide,show 5 < (6:ℕ) by decide,ite_true]
  push_cast
  field_simp
  ring

private lemma integer_tol (t : ℕ) : (0.000011:ℝ)*t+1 ≤ tol t := by
  have hl : 11*t < 1000000*(11*t/1000000+1) := Nat.lt_mul_div_succ _ (by decide)
  have hl' : 11*(t:ℝ) < 1000000*((((11*t/1000000:ℕ):ℝ))+1) := by exact_mod_cast hl
  rw [tol,Nat.cast_add,Nat.cast_ofNat]
  linarith

private theorem trunc {v w : ℝ} {a b d t : ℕ} (hd : 0 < d) (h₀ : 0 ≤ v)
    (hv : |v-w| ≤ 0.000011*t)
    (he : w*d = (a:ℝ)-b) :
    |v - (↑((a-b)/d) : ℝ)| ≤ (tol t:ℝ) := by
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  have h₁ : (↑((a-b)/d) : ℝ) ≤ max 0 w := by
    rcases le_total b a with h|h
    · apply le_trans _ (le_max_right _ w)
      apply le_of_mul_le_mul_right _ hd'
      rw [he,← Nat.cast_sub h]
      exact_mod_cast Nat.div_mul_le_self (a-b) d
    · simp only [Nat.sub_eq_zero_of_le h,Nat.zero_div,Nat.cast_zero,le_max_iff,le_refl,true_or]
  have h₂ : w ≤ (↑((a-b)/d) : ℝ)+1 := by
    apply le_of_mul_le_mul_right _ hd'
    rw [he]
    have hl : (a:ℝ)-b ≤ ↑(a-b) := by
      rcases le_total b a with h|h
      · rw [Nat.cast_sub h]
      · rw [Nat.sub_eq_zero_of_le h,Nat.cast_zero]
        exact sub_nonpos.mpr (Nat.cast_le.mpr h)
    refine hl.trans ?_
    exact_mod_cast ((Nat.lt_mul_div_succ (a-b) hd).le.trans_eq (mul_comm _ _))
  rw [abs_sub_le_iff] at hv ⊢
  rcases le_total 0 w with hw|hw
  · rw [max_eq_right hw] at h₁
    constructor <;> linarith only [h₀,h₁,h₂,hv.1,hv.2,integer_tol t]
  · rw [max_eq_left hw] at h₁
    constructor <;> linarith only [h₀,h₁,h₂,hv.1,hv.2,integer_tol t,
      Nat.cast_nonneg (α:=ℝ) ((a-b)/d)]

include h
theorem beyond {x : ℝ} (hx : 8 ≤ x) :
    2.67159 ≤ moment (cumulative ρ) x ∧ moment (cumulative ρ) x ≤ 2.67161 := by
  have hv : 2671605*(2^58:ℤ) ≤ 1000000*atOne 4095 := by decide +kernel
  have hw : 2.671605 ≤ P 4095 1/2^58 := by
    have ht := Int.cast_le (R:=ℝ) |>.mpr hv
    unfold atOne at ht
    push_cast at ht
    unfold P p
    linarith only [ht]
  have he := enclosure h (i:=4095) (by decide) (t:=1) (by simp)
  rw [show (((4095:ℕ):ℝ)+1)/512 = 8 by norm_num] at he
  exact ⟨le_trans (by linarith only [hw,(abs_le.mp he).1]) (Moment.mono h.profile hx),
    (Moment.upper h.profile _).trans (by linarith only [eg_bounds.2])⟩

lemma mid {t r : ℕ} (ht : 0 < t) (hr : r < 8*t) :
    |t * moment (cumulative ρ) ((r:ℝ)/t) - approx t r| ≤ (tol t:ℝ) := by
  let i := 512*r/t
  let a := 512*r%t
  have ht' : 0 < (t:ℝ) := by exact_mod_cast ht
  have hi : i < 4096 := (Nat.div_lt_iff_lt_mul ht).mpr (by omega)
  have h₀ : (a:ℝ)/t ∈ Icc (0:ℝ) 1 :=
    ⟨by positivity, (div_le_one ht').mpr (by exact_mod_cast (Nat.mod_lt (512*r) ht).le)⟩
  have hx : ((i:ℝ)+ (a:ℝ)/t)/512 = (r:ℝ)/t := by
    have hh : (a:ℝ) + t*(i:ℝ) = 512*r := by
      exact_mod_cast Nat.mod_add_div (512*r) t
    field_simp
    linarith only [hh]
  have he := enclosure h hi h₀
  rw [hx] at he
  have he' := mul_le_mul_of_nonneg_right he ht'.le
  have hm := cast_num i a t ht
  apply trunc (w:=P i ((a:ℝ)/t)/2^58*t) (by positivity)
    (mul_nonneg ht'.le (Moment.nonneg h.profile _))
  · rw [mul_comm (t:ℝ),← sub_mul,abs_mul,abs_of_pos ht']
    exact he'
  · push_cast
    norm_num at hm ⊢
    exact hm

lemma eval {t : ℕ} (ht : 0 < t) (r : ℕ) :
    (lo t r:ℝ) ≤ t * moment (cumulative ρ) ((r:ℝ)/t) ∧
      t * moment (cumulative ρ) ((r:ℝ)/t) ≤ (hi t r:ℝ) := by
  have hv : 0 < (t:ℝ) := by exact_mod_cast ht
  unfold lo hi
  by_cases hz : 16*r ≤ t
  · have hh : (r:ℝ)/t ≤ 1/16 := by
      rw [div_le_div_iff₀ hv (by norm_num),one_mul,mul_comm]
      exact_mod_cast hz
    rw [ite_eq_left hz,ite_eq_left hz, Moment.zero h.profile hh, mul_zero,Nat.cast_zero]
    exact ⟨le_rfl,le_rfl⟩
  rw [ite_eq_right hz,ite_eq_right hz]
  by_cases hu : 8*t ≤ r
  · rw [ite_eq_left hu,ite_eq_left hu]
    obtain ⟨h₁,h₂⟩ := beyond h (x:=(r:ℝ)/t) ((le_div_iff₀ hv).mpr (by exact_mod_cast hu))
    constructor
    · have hF : (((267159*t/100000:ℕ):ℝ))*100000 ≤ 267159*(t:ℝ) :=
        by exact_mod_cast Nat.div_mul_le_self (267159*t) 100000
      linarith only [hF,mul_le_mul_of_nonneg_left h₁ hv.le]
    · have hF : 267161*(t:ℝ) < 100000*((((267161*t/100000:ℕ):ℝ))+1) :=
        by exact_mod_cast Nat.lt_mul_div_succ (267161*t) (by decide : 0 < 100000)
      rw [Nat.cast_add,Nat.cast_one]
      linarith only [hF,mul_le_mul_of_nonneg_left h₂ hv.le]
  rw [ite_eq_right hu,ite_eq_right hu]
  obtain ⟨h₁,h₂⟩ := abs_sub_le_iff.mp (mid h ht (not_le.mp hu))
  constructor
  · rcases le_total (tol t) (approx t r) with h₀|h₀
    · rw [Nat.cast_sub h₀]
      linarith only [h₂]
    · rw [Nat.sub_eq_zero_of_le h₀,Nat.cast_zero]
      exact mul_nonneg hv.le (Moment.nonneg h.profile _)
  · rw [Nat.cast_add]
    linarith only [h₁]
end
end Ptwo.MTable
