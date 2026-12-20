import Ptwo.ChooseCalc

/-! First crossing of the prescribed product level. -/

noncomputable section
open Real Finset
namespace Ptwo.Choose

variable {x t : ℝ} {m n : ℕ}

theorem factor_le (hm : 2 ≤ m) (hmn : m ≤ n) : factor n ≤ factor m := by
  have h₁ : 2 ≤ (m:ℝ) := by exact_mod_cast hm
  have h₂ : (m:ℝ) ≤ n := Nat.cast_le.mpr hmn
  rw [factor,factor,div_le_div_iff₀ (by linarith) (by linarith)]
  linarith only [h₂]

theorem jump (hn : 2 ≤ n) : T ((n+1:ℕ):ℝ) ≤ T n * factor n := by
  by_cases hp : n.Prime
  · rw [Nat.cast_add,Nat.cast_one,next_cell hp]
    exact le_rfl
  · have he : below ((n+1:ℕ):ℝ) = below n := by
      rw [below,Nat.ceil_natCast,Nat.primesBelow_succ,ite_eq_right hp,below,Nat.ceil_natCast]
    have ht : T ((n+1:ℕ):ℝ) = T n := by rw [T,T,he]
    rw [ht]
    refine le_mul_of_one_le_right (T_pos _).le ?_
    have h : 2 ≤ (n:ℝ) := by exact_mod_cast hn
    rw [factor,one_le_div (by linarith)]
    linarith

theorem crossing {X : ℝ} (hm : 2 ≤ m) (hlo : T m < t) (hhi : t ≤ T X)
    (hx : (⌈X⌉₊:ℝ) ≤ x) :
    ∃ Z : ℝ, (m:ℝ) ≤ Z ∧ Z ≤ x ∧ t ≤ T Z ∧ T Z ≤ t * factor m := by
  classical
  have he : below (⌈X⌉₊:ℝ) = below X := by rw [below,Nat.ceil_natCast]; rfl
  have ht : T (⌈X⌉₊:ℝ) = T X := by rw [T,T,he]
  have h₁ : t ≤ T (⌈X⌉₊:ℝ) := ht.symm ▸ hhi
  have hex : ∃ n : ℕ, t ≤ T n := ⟨⌈X⌉₊,h₁⟩
  let n := Nat.find hex
  have hn : t ≤ T n := Nat.find_spec hex
  have hnm : m < n := lt_of_not_ge fun h =>
    hlo.not_ge (hn.trans (T_mono (Nat.cast_le.mpr h)))
  have hnx : n ≤ ⌈X⌉₊ := Nat.find_min' hex h₁
  have hp : T ((n-1:ℕ):ℝ) < t := lt_of_not_ge (Nat.find_min hex
    (show n-1<n by omega))
  have hf : 0 ≤ factor (n-1) := by
    have h₀ : 2 ≤ ((n-1 : ℕ):ℝ) := by exact_mod_cast (show 2 ≤ n-1 by omega)
    exact div_nonneg (Nat.cast_nonneg _) (by linarith)
  refine ⟨n,Nat.cast_le.mpr hnm.le,(Nat.cast_le.mpr hnx).trans hx,hn,?_⟩
  calc
    _ ≤ T ((n-1:ℕ):ℝ) * factor (n-1) := by
      have h := jump (show 2 ≤ n-1 by omega)
      rwa [Nat.sub_add_cancel (by omega : 1 ≤ n)] at h
    _ ≤ _ := mul_le_mul hp.le (factor_le hm (by omega)) hf
      ((T_pos _).trans hp).le

theorem crossing_hi (hrs : Rosser23) (ha : AxlerProduct)
    (hl : 21.75 ≤ L x) {a : ℝ} (hu : a ≤ 0.2) :
    a * L x ≤ T (Repeat.cutoff x/2) ∧ (⌈Repeat.cutoff x/2⌉₊:ℝ) ≤ Repeat.cutoff x := by
  have hh : 5 < Repeat.cutoff x := by
    unfold Repeat.cutoff
    linarith only [hl,add_one_le_exp (0.35 * L x)]
  have hL : 0 < L x := by linarith
  have h := (Early.mark_logs hrs ha (by linarith : 2 < Repeat.cutoff x/2)).2
  rw [log_div (by linarith : Repeat.cutoff x ≠ 0) (by norm_num)] at h
  have he : log (Repeat.cutoff x) = 0.35 * L x := log_exp _
  rw [he] at h
  constructor
  · linarith only [hl,h,log_two_lt_d9,mul_le_mul_of_nonneg_right hu hL.le]
  · linarith only [hh,Nat.ceil_lt_add_one (by linarith : 0 ≤ Repeat.cutoff x/2)]

end Ptwo.Choose
