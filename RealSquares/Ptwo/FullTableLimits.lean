import Ptwo.FullPolySum

/-! Reading the subinterval prices and the short exact cubic sums. -/

noncomputable section
open Real Finset Ptwo.Fixed
namespace Ptwo.Full.Table

def cLower (r : ℝ) : ℝ :=
  if 5 ≤ r then 1.14 else if 3.5 ≤ r then 1.09 else if 3 ≤ r then 0.98 else 0

def sLower (r : ℝ) : ℝ :=
  if 2 ≤ r then 0.8 else if 1.5 ≤ r then 0.65 else if 1.1 ≤ r then 0.6
  else if 0.694 ≤ r then 0.52 else 0.14

theorem cLower_mono : Monotone cLower := by
  intro a b hab
  unfold cLower
  split_ifs <;> linarith

theorem sLower_mono : Monotone sLower := by
  intro a b hab
  unfold sLower
  split_ifs <;> linarith

theorem cLower_eq (h : ℕ) : cLower (value h) = value (clow h) := by
  have he (n : ℕ) : n ≤ h ↔ value n ≤ value h := value_le.symm
  simp only [clow,he]
  norm_num [cLower,value,S]
  split_ifs <;> norm_num

theorem sLower_eq (h : ℕ) : sLower (value h) = value (slow h) := by
  have he (n : ℕ) : n ≤ h ↔ value n ≤ value h := value_le.symm
  simp only [slow,he]
  norm_num [sLower,value,S]
  split_ifs <;> norm_num

theorem small_sum_eq (b p n : ℕ) :
    smallSum b p n = ∑ d ∈ Icc 1 n, smallTerm b p d := by
  induction n with
  | zero => simp [smallSum]
  | succ n ih =>
    rw [smallSum, ih, sum_Icc_succ_top (by omega)]

theorem smallTerm_le {p : ℕ} (hp : 0 < p) (b d : ℕ) :
    value (smallTerm b p d) ≤ value (unit d) * (1/(1+1.55*((b:ℝ)*d/p)^3)) := by
  unfold smallTerm
  refine (value_floor (by positivity : 0 < 20*p^3+31*(b*d)^3)).1.trans_eq ?_
  push_cast
  unfold value
  rw [div_pow]
  have := scale_pos
  field_simp
  ring

theorem smallSum_ok {b p : ℕ} {r : ℝ} (h : Mesh r b p) :
    value (smallSum b p (p/b)) ≤ F 3 1.55 r := by
  rw [small_sum_eq,value_sum]
  refine (sum_le_sum (fun d _ => smallTerm_le h.hp b d)).trans ?_
  exact h.lower (by norm_num) _ (fun d hd => h.cubic_left hd _ (by norm_num))

theorem exp_three : exp 3 < 21 := by
  rw [show (3:ℝ) = (↑(3:ℕ):ℝ)*1 by norm_num, exp_nat_mul]
  exact (pow_le_pow_left₀ (exp_pos _).le exp_one_lt_d9.le 3).trans_lt (by norm_num)

theorem exp_six : exp 6 < 512 := by
  rw [show (6:ℝ) = 3+3 by norm_num, exp_add]
  have := exp_three
  nlinarith only [this,exp_pos 3]

structure Certified (r : ℝ) : Prop where
  cLo : r + cLower r ≤ F 3 0.64 r
  cHi : F 3 0.546 r ≤ r + 1.26
  hHi : F (1/2) 0.2 r ≤ r + 1.25
  hLo : r < 6 → r ≤ F (1/2) 0.2 r
  sLo : r < 3 → r + sLower r ≤ F 3 1.55 r

theorem certified {b p e : ℕ} {r : ℝ} (h : Mesh r b p) (he : b = 2^e)
    (hp : pass (pre (p/b)) b e p (hm p) = true) : Certified r := by
  obtain ⟨hl,hu⟩ := log_mesh h.hr h.hp he h.lo h.hi
  simp only [pass,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at hp
  obtain ⟨⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩,h₅⟩ := hp
  constructor
  · refine le_trans ?_ h.cubicLo_ok
    have hh := mono h₁
    rw [value_add,← cLower_eq] at hh
    exact (add_le_add hu (cLower_mono hu)).trans hh
  · have hh := mono h₂
    rw [value_add,show value 12600000000 = 1.26 by norm_num [value,S]] at hh
    exact h.cubicHi_ok.trans (hh.trans (add_le_add hl le_rfl))
  · have hh := mono h₃
    rw [value_add,show value 12500000000 = 1.25 by norm_num [value,S]] at hh
    exact h.halfHi_ok.trans (hh.trans (add_le_add hl le_rfl))
  · intro hr
    have hn : p/b < 512 := by
      rw [← h.floor_eq]
      exact (Nat.floor_lt (exp_pos _).le).mpr
        (by simpa using (exp_lt_exp.mpr hr).trans exp_six)
    exact hu.trans ((mono (h₄.resolve_left hn.not_ge)).trans h.halfLo_ok)
  · intro hr
    have hn : p/b < 21 := by
      rw [← h.floor_eq]
      exact (Nat.floor_lt (exp_pos _).le).mpr
        (by simpa using (exp_lt_exp.mpr hr).trans exp_three)
    have hh := mono (h₅.resolve_left hn.not_ge)
    rw [value_add,← sLower_eq] at hh
    exact (add_le_add hu (sLower_mono hu)).trans (hh.trans (smallSum_ok h))

end Ptwo.Full.Table
