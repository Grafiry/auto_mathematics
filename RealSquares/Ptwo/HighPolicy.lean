import Ptwo.HighCalc

/-! The quantized gain attached to a complete block. Truncating the
increasing and decreasing pieces in opposite directions guarantees that
every selected radius satisfies the analytic error condition. -/
noncomputable section
open Finset Real
namespace Ptwo.High
open Fixed

def bucket (t : ℝ) : ℕ := ⌊t*S⌋₊
lemma bucket_le {t : ℝ} (ht : 0 ≤ t) : value (bucket t) ≤ t := by
  rw [value,div_le_iff₀ scale_pos]
  exact Nat.floor_le (mul_nonneg ht scale_pos.le)
lemma bucket_hi (t : ℝ) : t < value (bucket t + 1) := by
  rw [value,lt_div_iff₀ scale_pos,Nat.cast_add_one]
  exact Nat.lt_floor_add_one _
lemma bucket_ge {t : ℝ} {b : ℕ} (h : value b ≤ t) : b ≤ bucket t :=
  Nat.le_floor ((div_le_iff₀ scale_pos).mp h)

lemma value_natmul (n k : ℕ) : value (n*k) = n * value k := by
  simp only [value,Nat.cast_mul];ring
lemma value_min (a b : ℕ) : value (min a b) = min (value a) (value b) := mono.map_min
lemma value_max (a b : ℕ) : value (max a b) = max (value a) (value b) := mono.map_max

lemma rise_mono (s : Scene) : Monotone (rise s) := by
  intro b c h
  unfold rise
  exact min_le_min (Nat.div_le_div_right (Nat.sub_le_sub_right h _))
    (Nat.div_le_div_right (Nat.sub_le_sub_right h _))

lemma fall_anti (s : Scene) : Antitone (fall s) := by
  intro b c h
  unfold fall
  have hu := Nat.sub_le_sub_left h S
  exact max_le_max (Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.mul_le_mul_left _ hu) _))
    (max_le_max (Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.mul_le_mul_left _ hu) _))
      (Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.mul_le_mul_left _ hu) _)))

lemma gain_bounds (s : Scene) {b c i : ℕ} (h : b ≤ i) (h' : i ≤ c) :
    lowerGain s b c ≤ gain s i ∧ gain s i ≤ upperGain s b c :=
  ⟨min_le_min (rise_mono _ h) (fall_anti _ (Nat.add_le_add_right h' _)),
    min_le_min (rise_mono _ h') (fall_anti _ (Nat.add_le_add_right h _))⟩

lemma bias_eq (s : Scene) (n : ℕ) :
    value (bias s n) = (n/100 + (s.logUpper:ℝ)) * value s.h1 := by
  unfold bias Scene.h1 micro value
  push_cast
  ring

lemma upper_exp {s : Scene} (hs : 1000 ≤ s.hi) :
    1 - 36*value s.h1 ≤ Real.exp (s.logUpper:ℝ) * value s.h1 := by
  rw [Scene.logUpper,Scene.h1,micro_value]
  split
  · rename_i h
    have hb := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.718)
      (by linarith [Real.exp_one_gt_d9] : (2.718:ℝ) ≤ Real.exp 1) 5
    rw [← Real.exp_nat_mul] at hb
    norm_num at hb ⊢
    have hlo : (5450:ℝ) ≤ s.hi := by exact_mod_cast h
    nlinarith
  split
  · rename_i h
    have hb := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.718)
      (by linarith [Real.exp_one_gt_d9] : (2.718:ℝ) ≤ Real.exp 1) 6
    rw [← Real.exp_nat_mul] at hb
    norm_num at hb ⊢
    have hlo : (2300:ℝ) ≤ s.hi := by exact_mod_cast h
    nlinarith
  · have hb := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.718)
      (by linarith [Real.exp_one_gt_d9] : (2.718:ℝ) ≤ Real.exp 1) 7
    rw [← Real.exp_nat_mul] at hb
    norm_num at hb ⊢
    have hlo : (1000:ℝ) ≤ s.hi := by exact_mod_cast hs
    nlinarith

variable {s : Scene} {m : Mesh} {x Z u : ℝ} {n : ℕ}

lemma bias_lower (h : Applies s x Z) (hs : 1000 ≤ s.hi) (hu : 100 ≤ u)
    (hhi : u/L x ≤ 1-36*value s.h1) (k : ℕ) :
    ((k:ℝ)/100 + Real.log u)/L x ≤ value (bias s k) := by
  have hl := h.lpos
  have hu0 : 0 < u := by linarith
  have he := hhi.trans (upper_exp hs)
  have he' : u / Real.exp (s.logUpper:ℝ) ≤ value s.h1 * L x := by
    rw [div_le_iff₀ (Real.exp_pos _)]
    exact ((div_le_iff₀ hl).mp he).trans_eq (by ring)
  have hlog := Real.log_le_sub_one_of_pos (div_pos hu0 (Real.exp_pos (s.logUpper:ℝ)))
  rw [Real.log_div hu0.ne' (Real.exp_pos _).ne',Real.log_exp] at hlog
  have hge : 1 ≤ value s.h1*L x := (div_le_iff₀ hl).mp h.h_upper
  have hg : 1 ≤ (s.logUpper:ℝ) := by unfold Scene.logUpper; split_ifs <;> norm_num
  rw [bias_eq,div_le_iff₀ hl]
  linarith only [he',hlog,mul_le_mul_of_nonneg_left hge (show 0 ≤ (k:ℝ)/100 +
    s.logUpper - 1 by linarith [Nat.cast_nonneg (α:=ℝ) k])]

lemma gain_one {A B d g : ℕ} (hd : 0 < d) (hg : 0 < g) (h : g ≤ (A-B)/d) :
    d * value g + value B ≤ value A := by
  have he := (Nat.le_div_iff_mul_le hd).mp h
  have hp := Nat.mul_pos hg hd
  rw [← value_natmul,← value_add,value_le,mul_comm]
  omega

lemma schedule_le (h : Applies s x Z) (hs : 1000 ≤ s.hi) (hu : 100 ≤ u)
    (hn : value n ≤ u/L x) (hn' : u/L x ≤ value (n+1))
    (hu' : value (n+1) ≤ 1-36*value s.h1) (hg : 0 < gain s n) :
    L x * value (gain s n) ≤ slack (L x) u := by
  have hl := h.lpos
  have hv : n+1 ≤ S := value_le.mp ((hu'.trans (sub_le_self _ (by
    have := h.h_upper_pos; positivity))).trans_eq value_S.symm)
  have hneg := bias_lower h hs hu (hn'.trans hu')
  have h₁ := gain_one (by norm_num : (0:ℕ) < 2) hg
    ((min_le_left (rise s n) (fall s (n+1))).trans (min_le_left
      ((n-(5000000000+bias s 1852))/2) ((n-2*bias s 1852)/6)))
  have h₂ := gain_one (by norm_num : (0:ℕ) < 6) hg
    ((min_le_left (rise s n) (fall s (n+1))).trans (min_le_right
      ((n-(5000000000+bias s 1852))/2) ((n-2*bias s 1852)/6)))
  rw [value_add,show value 5000000000 = 0.5 by norm_num [value,S]] at h₁
  rw [value_natmul] at h₂
  norm_num only [Nat.cast_ofNat] at h₁ h₂
  have h₃ : gain s n ≤ fall s (n+1) := min_le_right _ _
  rw [slack,le_min_iff,le_min_iff,le_max_iff,le_max_iff]
  have help (k : ℕ) : k/100 + Real.log u ≤ value (bias s k)*L x :=
    (div_le_iff₀ hl).mp (hneg k)
  have huv := (le_div_iff₀ hl).mp hn
  have hvu := (div_le_iff₀ hl).mp hn'
  have ha := help 1852
  norm_num only [Nat.cast_ofNat] at ha
  refine ⟨?_,?_,?_⟩
  · linarith only [ha,huv,mul_le_mul_of_nonneg_right h₁ hl.le]
  · linarith only [ha,huv,mul_le_mul_of_nonneg_right h₂ hl.le]
  rw [fall,le_max_iff,le_max_iff] at h₃
  unfold diagSlack
  rcases h₃ with he|he|he
  · left
    have hz := gain_one (by decide : (0:ℕ) < 5) hg he
    rw [value_natmul,value_natmul,value_sub hv,value_S] at hz
    have hb := help 1778
    norm_num only [Nat.cast_ofNat] at hz hb
    rw [le_div_iff₀ (by norm_num)]
    linarith only [hvu,hb,mul_le_mul_of_nonneg_right hz hl.le]
  · right;left
    have hz := gain_one (by decide : (0:ℕ) < 9) hg he
    rw [value_natmul,value_natmul,value_sub hv,value_S] at hz
    have hb := help 1584
    norm_num only [Nat.cast_ofNat] at hz hb
    rw [le_div_iff₀ (by norm_num)]
    linarith only [hvu,hb,mul_le_mul_of_nonneg_right hz hl.le]
  · right;right
    have hz := gain_one (by decide : (0:ℕ) < 19) hg he
    rw [value_natmul,value_natmul,value_sub hv,value_S] at hz
    have hb := help 1672
    norm_num only [Nat.cast_ofNat] at hz hb
    rw [le_div_iff₀ (by norm_num)]
    linarith only [hvu,hb,mul_le_mul_of_nonneg_right hz hl.le]

end Ptwo.High
