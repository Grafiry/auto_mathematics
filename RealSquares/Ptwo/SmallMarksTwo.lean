import Ptwo.SmallMarksWeights

/-! Treating p = 2 without a prime-product shift. -/

noncomputable section
open Real Finset
namespace Ptwo.SmallMarks

variable {x Z a : ℝ}

theorem below_two : below 2 = ∅ := by
  apply eq_empty_of_forall_notMem
  intro p hp
  have h := (mem_below.mp hp).2.two_le
  have h' : (p:ℝ) < 2 := (mem_below.mp hp).1
  exact (not_lt.mpr (by exact_mod_cast h)) h'

theorem V_two : V 2 = 1 := by
  have := eg_pos
  rw [V,T,below_two,prod_empty,mul_one,mul_inv_cancel₀ eg_pos.ne',inv_one]

theorem H_large (hx : 1 ≤ x) (hl : 21.75 ≤ L x) :
    600000000 ≤ H x := by
  have he : (2.71:ℝ)^21 ≤ x+1 := by
    calc
      _ ≤ exp 1 ^ 21 := pow_le_pow_left₀ (by norm_num) (by linarith only [exp_one_gt_d9]) _
      _ = exp ((↑(21:ℕ):ℝ)*1) := (exp_nat_mul 1 21).symm
      _ ≤ exp (L x) := exp_le_exp.mpr (by push_cast; linarith only [hl])
      _ = _ := exp_log (by linarith : 0 < x+1)
  unfold H
  linarith only [he]

theorem radius_two_sq (hx : 1 ≤ x) : radius x 2 ^ 2 = H x := by
  rw [radius_sq hx Nat.prime_two]
  push_cast
  ring

theorem L_le_radius (hx : 1 ≤ x) (hl : 0 ≤ L x) : L x ≤ 2 * radius x 2 := by
  have h₁ : L x ≤ exp (L x/2) := by
    rw [show L x/2 = L x/4 + L x/4 by ring,exp_add,← sq]
    refine le_trans ?_ (pow_le_pow_left₀ (by positivity) (add_one_le_exp (L x/4)) 2)
    nlinarith only [sq_nonneg (L x-4)]
  have hr := radius_pos hx Nat.prime_two
  refine h₁.trans ((sq_le_sq₀ (exp_pos _).le (by positivity)).mp ?_)
  rw [sq (exp _),← exp_add,add_halves, L,exp_log (by linarith : 0 < x+1),
    mul_pow,radius_two_sq hx]
  unfold H
  linarith

theorem two_price (hx : 1 ≤ x) (hl : 21.75 ≤ L x) :
    L x / Gram.G {1} (weights (radius x 2)) / 2 ≤ basic x 2 + 0.000000001 := by
  have hr := radius_pos hx Nat.prime_two
  have hl' : 0 ≤ L x := by linarith
  have hh := H_positive hx
  have he : 0.546 * L x / (2 * radius x 2 ^ 3) ≤ 0.000000001 := by
    calc
      _ ≤ 0.546 * (2*radius x 2) / (2 * radius x 2 ^ 3) :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (L_le_radius hx hl') (by norm_num)) (by positivity)
      _ = 0.546 / H x := by rw [← radius_two_sq hx]; field_simp
      _ ≤ _ := by
        rw [div_le_iff₀ hh]
        linarith only [H_large hx hl]
  rw [Gram.G, sum_singleton, weights, Nat.totient_one, Nat.cast_one,one_mul,
    one_div,div_inv_eq_mul,basic,Nat.cast_ofNat,V_two]
  exact le_trans (le_of_eq (by ring)) (add_le_add le_rfl he)

theorem choose_two (hloc : LocalBound) (hs : CellMass.ShiftOK) (h : Budget x Z a) :
    ∃ S y, Permit x 2 S y ∧ cost x 2 S y ≤ basic x 2 + 0.000000001 := by
  have h₂ : 2 ∈ below Z := mem_below.mpr ⟨by norm_num; linarith only [h.hz],Nat.prime_two⟩
  have hr := h.radius_big hs h₂
  have hR₁ : 1 ≤ radius x 2 :=
    (one_le_exp (by norm_num : (0:ℝ) ≤ 10)).trans ((le_log_iff_exp_le
      (radius_pos h.hx Nat.prime_two)).mp hr)
  obtain ⟨y,hy,hcost⟩ := select_weights hloc h.hx h.Lpos.le Nat.prime_two hr
    (mem_singleton_self 1) fun d hd => by
      rw [mem_singleton.mp hd]
      exact ⟨squarefree_one,by simpa using hR₁,by simp⟩
  rw [Nat.cast_ofNat] at hcost
  exact ⟨_,y,hy,hcost.trans (two_price h.hx h.hl)⟩

end Ptwo.SmallMarks
