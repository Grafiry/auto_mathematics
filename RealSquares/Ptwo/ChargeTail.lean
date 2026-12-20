import Ptwo.ChargeTailSmall

/-!
# Large square factors and open endpoints

For the upper half, fixing the positive cofactor b leaves an interval
of length at most one for p. The strict endpoints imply uniqueness
also for b = 1. The proof below keeps both inequalities strict.
-/

noncomputable section
open Finset
namespace Ptwo.Charge

variable {x Z Y ell : ℝ} {b p m : ℕ}

open Classical in
def cofBand (x : ℝ) (b : ℕ) := (band x).filter fun m => ∃ p : ℕ, m = b*p^2

def highSquares (x Y : ℝ) := (Icc 1 ⌊Y⌋₊).biUnion (cofBand x)

open Classical in
def squareBand (x Z : ℝ) := (band x).filter (largeSquare Z)

private theorem sqrt_window (hx : 1 ≤ x) (hm : b*p^2 ∈ band x) :
    x < Real.sqrt b * p ∧ Real.sqrt b * p < x+1 := by
  obtain ⟨hl,hu⟩ := (mem_filter.mp hm).2
  push_cast at hl hu
  have he : (Real.sqrt b * (p:ℝ))^2 = b*(p:ℝ)^2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  rw [← he] at hl hu
  exact ⟨(sq_lt_sq₀ (by linarith) (by positivity)).mp hl,
    (sq_lt_sq₀ (by positivity) (by positivity)).mp hu⟩

theorem cof_card (hx : 1 ≤ x) (hb : 1 ≤ b) : (cofBand x b).card ≤ 1 := by
  classical
  have hbs : 1 ≤ Real.sqrt b := Real.one_le_sqrt.mpr (by exact_mod_cast hb)
  have hlt : ∀ p q : ℕ, b*p^2 ∈ band x → b*q^2 ∈ band x → ¬ p < q := by
    intro p q hp hq hpq
    have h₁ := (sqrt_window hx hp).1
    have h₂ := (sqrt_window hx hq).2
    have h₃ : (p:ℝ)+1 ≤ q := by exact_mod_cast hpq
    linarith only [h₁,h₂,hbs,mul_le_mul_of_nonneg_left h₃ (Real.sqrt_nonneg b)]
  refine card_le_one.mpr ?_
  intro m hm n hn
  obtain ⟨hp,p,rfl⟩ := mem_filter.mp hm
  obtain ⟨hq,q,rfl⟩ := mem_filter.mp hn
  rw [le_antisymm (le_of_not_gt (hlt q p hq hp)) (le_of_not_gt (hlt p q hp hq))]

theorem high_card (hx : 1 ≤ x) (hy : 0 ≤ Y) :
    ((highSquares x Y).card : ℝ) ≤ Y := by
  have h : (highSquares x Y).card ≤ ⌊Y⌋₊ := by
    unfold highSquares
    refine card_biUnion_le.trans ?_
    calc
      _ ≤ ∑ _ ∈ Icc 1 ⌊Y⌋₊, 1 :=
        sum_le_sum fun b hb => cof_card hx (mem_Icc.mp hb).1
      _ = _ := by simp [Nat.card_Icc]
  exact (Nat.cast_le.mpr h).trans (Nat.floor_le hy)

private theorem cofactor_le (hy : 0 < Y) (hp : Y < (p:ℝ))
    (hm : ((b*p^2 : ℕ):ℝ) < Y^3) : (b:ℝ) ≤ Y := by
  push_cast at hm
  by_contra! h
  have h' : Y^3 ≤ (b:ℝ)*p^2 := by
    rw [pow_succ']
    exact mul_le_mul h.le (pow_le_pow_left₀ hy.le hp.le 2) (sq_nonneg _) (Nat.cast_nonneg _)
  exact (not_le.mpr hm) h'

theorem square_cover (hx : 1 ≤ x) (hL : L x ≤ ell) (Z : ℝ) :
    squareBand x Z ⊆ lowSquares x Z (Real.exp (2*ell/3)) ∪ highSquares x (Real.exp (2*ell/3)) := by
  classical
  intro m hm
  obtain ⟨hm',p,hp,hzp,hd⟩ := mem_filter.mp hm
  rcases le_or_gt (p:ℝ) (Real.exp (2*ell/3)) with hsmall|hlarge
  · exact mem_union.mpr (.inl (mem_biUnion.mpr ⟨p,
      mem_Icc.mpr ⟨Nat.ceil_le.mpr hzp, Nat.le_floor hsmall⟩, mem_filter.mpr ⟨hm', hd⟩⟩))
  · obtain ⟨b,hb⟩ := hd
    rw [Nat.mul_comm] at hb
    subst m
    have h₀ : 1 ≤ b := Nat.pos_of_mul_pos_right (mem_Icc.mp (mem_filter.mp hm').1).1
    have he : (Real.exp (2*ell/3))^3 = Real.exp (2*ell) := by
      rw [← Real.exp_nat_mul]
      push_cast
      congr 1
      ring
    have h₁ := cofactor_le (b:=b) (Real.exp_pos _) hlarge (he.symm ▸ band_upper hx hL hm')
    exact mem_union.mpr (.inr (mem_biUnion.mpr ⟨b, mem_Icc.mpr ⟨h₀, Nat.le_floor h₁⟩,
      mem_filter.mpr ⟨hm',p,rfl⟩⟩))

theorem square_card (hx : 1 ≤ x) (hL : L x ≤ ell) (hz : 1 < Z) :
    ((squareBand x Z).card : ℝ) ≤ 2*H x/(Z-1) + 2*Real.exp (2*ell/3) := by
  have h := (card_le_card (square_cover hx hL Z)).trans (card_union_le _ _)
  refine (Nat.cast_le.mpr h).trans ?_
  rw [Nat.cast_add]
  exact (add_le_add (low_card hx hz (Real.exp_pos _).le)
    (high_card hx (Real.exp_pos _).le)).trans_eq (by ring)

theorem weight_nonneg (x : ℝ) (m : ℕ) : 0 ≤ w x m := by
  unfold w W; split <;> positivity

theorem weight_le (x : ℝ) (m : ℕ) : w x m ≤ 1 := by
  unfold w W; split
  · exact Real.cos_sq_le_one _
  · exact zero_le_one

open Classical in
theorem tail_le (hx : 1 ≤ x) (hL : L x ≤ ell) (hell : 0 ≤ ell) (hz : 1 < Z) :
    (∑ m ∈ band x, w x m * (if largeSquare Z m then ell else 0)) / H x ≤ tail x ell Z := by
  have hh := H_pos hx
  have h : (∑ m ∈ squareBand x Z, w x m) ≤ ((squareBand x Z).card:ℝ) := by
    simpa using sum_le_sum (s:=squareBand x Z) (fun m _ => weight_le x m)
  simp only [mul_ite, mul_zero, ← sum_filter, ← sum_mul]
  change (∑ m ∈ squareBand x Z, w x m) * ell / H x ≤ _
  refine (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (h.trans (square_card hx hL hz)) hell) hh.le).trans_eq ?_
  unfold tail
  have hz' := sub_pos.mpr hz
  field_simp

end Ptwo.Charge
