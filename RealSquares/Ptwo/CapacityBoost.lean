import Ptwo.Capacity
import Ptwo.DickEval

/-! Enlarge the local radius at earlier marked primes. For 0 ≤ v < 6
use the certified Dickman integral on a mesh of 192 closed intervals.
The tail is analytic. The factor for the even case is exactly 8. -/
namespace Ptwo.Boost

def expNum (i : ℕ) := 1098^i
def expDen (i : ℕ) := 1000^i
def rightCap (i : ℕ) := if 23 ≤ i then expNum i else 0
def target (i : ℕ) := DickTable.hi 1122919 (31250*(i+1))
def check (i : ℕ) : Bool :=
  let a := expNum i
  let m := a + 3*expDen i
  let n := a + 24*expDen i
  decide (target i * m * n ≤ 1000000*(a*n + rightCap i*m))

set_option maxHeartbeats 0 in
theorem verified : checkTree (fun i => if i<192 then check i else true) 0 8 = true := by decide +kernel

noncomputable section
open Real CellMass

lemma exp_step : (1.098:ℝ) ≤ exp (3/32) := by
  have h := (abs_le.mp (Real.exp_bound (by norm_num : |(3/32:ℝ)| ≤ 1)
    (show 0 < 4 by decide))).1
  norm_num [Finset.sum_range_succ,Nat.factorial] at h
  linarith only [h]

lemma B_form {v : ℝ} (hv : 0 ≤ v) :
    B 3 v = exp (3*v)/(exp (3*v)+3) := by
  rw [B,ite_eq_left hv,neg_mul,exp_neg]
  field_simp

lemma B_even {v : ℝ} (hv : log 2 ≤ v) :
    B 3 (v-log 2) = exp (3*v)/(exp (3*v)+24) := by
  rw [B_form (sub_nonneg.mpr hv),mul_sub,exp_sub,
    show 3*log 2 = (↑(3:ℕ):ℝ)*log 2 by norm_num,exp_nat_mul,exp_log (by norm_num : (0:ℝ)<2)]
  field_simp
  ring

lemma fraction {a b c X : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hx : 0 < X)
    (h : a/b ≤ X) : a/(a+c*b) ≤ X/(X+c) := by
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  rw [div_le_iff₀ hb] at h
  linarith only [mul_le_mul_of_nonneg_left h hc.le]

lemma node_lower (i : ℕ) {v : ℝ} (hv : (i:ℝ)/32 ≤ v) :
    (expNum i:ℝ)/(expNum i+3*expDen i) + (rightCap i:ℝ)/(expNum i+24*expDen i)
     ≤ B 3 v + B 3 (v-log 2) := by
  have hp : 0 < (expNum i:ℝ) := by unfold expNum; positivity
  have hq : 0 < (expDen i:ℝ) := by unfold expDen; positivity
  have hh : (expNum i:ℝ)/expDen i ≤ exp (3*v) := by
    unfold expNum expDen
    push_cast
    rw [← div_pow, show (1098:ℝ)/1000 = 1.098 by norm_num]
    apply (pow_le_pow_left₀ (by norm_num) exp_step i).trans
    rw [← exp_nat_mul]
    exact exp_le_exp.mpr (by linarith)
  have hv' : 0 ≤ v := (by positivity : 0 ≤ (i:ℝ)/32).trans hv
  rw [B_form hv']
  apply add_le_add (fraction hp hq (by norm_num) (exp_pos _) hh)
  unfold rightCap
  split
  · rename_i hk
    have hi : (23:ℝ) ≤ i := by exact_mod_cast hk
    rw [B_even (by linarith only [log_two_lt_d9,hv,hi])]
    exact fraction hp hq (by norm_num) (exp_pos _) hh
  · rw [Nat.cast_zero,zero_div]
    exact CapacityTest.b_nn (by norm_num) _

lemma node_ok {i : ℕ} (hi : i < 192) :
    (target i:ℝ)/1000000 ≤ (expNum i:ℝ)/(expNum i+3*expDen i) +
      (rightCap i:ℝ)/(expNum i+24*expDen i) := by
  have hc := check_all verified (show i < 2^8 by omega)
  rw [ite_eq_left hi] at hc
  simp only [check,decide_eq_true_eq] at hc
  have hp : 0 < (expNum i:ℝ) := by unfold expNum; positivity
  have hq : 0 < (expDen i:ℝ) := by unfold expDen; positivity
  rw [div_add_div _ _ (by positivity) (by positivity),div_le_div_iff₀ (by norm_num) (by positivity),
    ← mul_assoc]
  have hh := Nat.cast_le (α:=ℝ) |>.mpr hc
  push_cast at hh
  linarith only [hh]

lemma node_upper {ρ : ℝ → ℝ} (h : Dickman ρ) (i : ℕ) {v : ℝ}
    (hv : v ≤ ((i:ℝ)+1)/32) : F (cumulative ρ) (T 3) v ≤ (target i:ℝ)/1000000 := by
  have ht : T 3 ≤ (1122919:ℝ)/1000000 := by rw [T_three]; linarith only [eg_inv_bounds.2]
  apply (F_mono_t h.profile (T_pos _) ht v).trans
  rw [le_div_iff₀' (by norm_num)]
  rw [← DickTable.hom (ρ:=ρ) (by norm_num : (0:ℝ)<1000000),mul_div_cancel₀ _ (by norm_num)]
  apply le_trans _ (DickTable.eval h (t:=1122919) (by decide) (31250*(i+1))).2
  push_cast
  exact F_mono_r h.profile (by norm_num) (by linarith only [hv])

lemma bound {ρ : ℝ → ℝ} (h : Dickman ρ) : Capacity (cumulative ρ) 3 0 0.999999 := by
  intro v hv
  rw [add_zero]
  rcases lt_or_ge v 6 with h₁|h₁
  · let i := ⌊32*v⌋₊
    have hi : i < 192 := (Nat.floor_lt (by positivity)).mpr (by norm_num; linarith)
    have hl : (i:ℝ)/32 ≤ v := (div_le_iff₀' (by norm_num)).mpr (Nat.floor_le (by positivity))
    have hu : v ≤ ((i:ℝ)+1)/32 := (le_div_iff₀' (by norm_num)).mpr (Nat.lt_floor_add_one _).le
    exact (mul_le_of_le_one_left (F_nonneg h.profile (T_pos _) v) (by norm_num)).trans
      ((node_upper h i hu).trans ((node_ok hi).trans (node_lower i hl)))
  · have ha : F (cumulative ρ) (T 3) v ≤ 2 :=
      (mul_le_mul_of_nonneg_left (h.jcap _) (T_pos _).le).trans_eq
        (by rw [T_three,mul_assoc,inv_mul_cancel₀ eg_pos.ne',mul_one])
    have he : 50000000 < exp (3*v) := Product.exp18lo.trans_le (exp_le_exp.mpr (by linarith))
    rw [B_form hv,B_even (by linarith only [log_two_lt_d9,h₁])]
    have hl : 0.999999 ≤ exp (3*v)/(exp (3*v)+3) :=
      (le_div_iff₀ (by positivity)).mpr (by linarith)
    have hu : 0.999999 ≤ exp (3*v)/(exp (3*v)+24) :=
      (le_div_iff₀ (by positivity)).mpr (by linarith)
    linarith only [hl,hu,ha]
end
end Ptwo.Boost
