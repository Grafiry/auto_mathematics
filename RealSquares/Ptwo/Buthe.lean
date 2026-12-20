import Ptwo.Defs
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr

/-! A published finite-range theta estimate eliminates a long initial
certificate. Both literature inequalities are used only at integer arguments. -/
noncomputable section
open Finset Chebyshev
namespace Ptwo

/-- J. Büthe, arXiv:1511.02032v2, Thm. 2, (1.6) and (1.7), integer arguments only. -/
def Buthe : Prop :=
  (∀ t : ℕ, 1423 ≤ t → t ≤ 10^19 → (t : ℝ) - theta t ≤ 1.95 * Real.sqrt t) ∧
  (∀ t : ℕ, 1 ≤ t → t ≤ 10^19 → 0.05 * Real.sqrt t < (t : ℝ) - theta t)

theorem prime_omega {p : ℕ} (hp : p.Prime) : Omega p = 1 := by
  rw [Omega, Nat.primeFactorsList_prime hp]; rfl

lemma hit_of_prime {x : ℝ} {p : ℕ} (hp : p.Prime)
    (h₁ : x^2 < p) (h₂ : (p:ℝ) < (x+1)^2) : p ∈ hits x :=
  mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.pos, Nat.le_floor h₂.le⟩,h₁,h₂⟩,
    (prime_omega hp).le.trans (by decide)⟩

lemma log_pos_base {x : ℝ} (hx : 1 ≤ x) : 0 < L x :=
  Real.log_pos (by linarith)

lemma theta_cost {x r t : ℝ} (hx : 1 ≤ x) (hr : x^2 ≤ r) (ht : r ≤ t) (ht' : t < (x+1)^2) :
    theta t - theta r ≤ (hits x).card * (2*L x) := by
  let A := Nat.primesLE ⌊t⌋₊ \ Nat.primesLE ⌊r⌋₊
  have hsub : Nat.primesLE ⌊r⌋₊ ⊆ Nat.primesLE ⌊t⌋₊ :=
    Nat.primesLE_mono (Nat.floor_mono ht)
  have hp : ∀ p ∈ A, p.Prime ∧ x^2 < p ∧ (p:ℝ) < (x+1)^2 := by
    intro p h
    obtain ⟨hu,hl⟩ := mem_sdiff.mp h
    obtain ⟨hu,hp⟩ := Nat.mem_primesLE.mp hu
    refine ⟨hp,?_, ((Nat.cast_le.mpr hu).trans (Nat.floor_le ((sq_nonneg x).trans (hr.trans ht)))).trans_lt ht'⟩
    exact lt_of_not_ge fun hh => hl (Nat.mem_primesLE.mpr ⟨Nat.le_floor (hh.trans hr),hp⟩)
  have hc : A ⊆ hits x := by
    intro p h
    obtain ⟨h₁,h₂,h₃⟩ := hp p h
    exact hit_of_prime h₁ h₂ h₃
  have hl := log_pos_base hx
  rw [theta_eq_sum_primesLE, theta_eq_sum_primesLE, ← sum_sdiff_eq_sub hsub]
  calc
    _ ≤ A.card • (2*L x) := by
      apply sum_le_card_nsmul
      intro p h
      obtain ⟨h₁,_,h₃⟩ := hp p h
      have hp' : 0 < (p:ℝ) := by exact_mod_cast h₁.pos
      simpa [Real.log_pow,L] using Real.log_le_log hp' h₃.le
    _ ≤ _ := by rw [nsmul_eq_mul]; gcongr

theorem quantitative_of_buthe (hb : Buthe) {x : ℝ} (hx : 37 ≤ x)
    (hu : (x+1)^2-1 ≤ 10^19) : H x / (210 * L x) < ((hits x).card:ℝ) := by
  have hx₁ : 1 ≤ x := by linarith
  let t := ⌈(x+1)^2 - 1⌉₊
  let r := ⌈x^2⌉₊
  have ht : (x+1)^2 - 1 ≤ (t:ℝ) := Nat.le_ceil _
  have ht' : (t:ℝ) < (x+1)^2 := by
    have hs := Nat.ceil_lt_add_one (show (0:ℝ) ≤ (x+1)^2-1 by nlinarith)
    dsimp [t]
    linarith only [hs]
  have hr : x^2 ≤ (r:ℝ) := Nat.le_ceil _
  have hr' : (r:ℝ) < x^2+1 := Nat.ceil_lt_add_one (sq_nonneg x)
  have hrt : (r:ℝ) ≤ t := by linarith only [ht,hr',hx]
  have htm : 1423 ≤ t := by exact_mod_cast (show 1423 ≤ (t:ℝ) by nlinarith [ht])
  have hrm : 1 ≤ r := by exact_mod_cast (show 1 ≤ (r:ℝ) by nlinarith [hr])
  have htu : t ≤ 10^19 := Nat.ceil_le.mpr (by norm_num at hu ⊢; exact hu)
  have hs := hb.1 t htm htu
  have hl := hb.2 r hrm (le_trans (Nat.cast_le.mp hrt) htu)
  have hs' : Real.sqrt t ≤ x+1 :=
    Real.sqrt_le_iff.mpr ⟨by linarith,ht'.le⟩
  have hl' : x ≤ Real.sqrt r := by
    simpa [Real.sqrt_sq (show 0 ≤ x by linarith)] using Real.sqrt_le_sqrt hr
  have hc := theta_cost hx₁ hr hrt ht'
  have hp := log_pos_base hx₁
  apply (div_lt_iff₀ (by positivity)).mpr
  unfold H
  linarith only [hs,hs',hl,hl',hc,hx,ht,hr']

theorem nonempty_of_quantitative {x : ℝ} (hx : 1 ≤ x)
    (hc : H x / (210*L x) < ((hits x).card:ℝ)) :
    ∃ m : ℕ, x^2 < m ∧ (m:ℝ) < (x+1)^2 ∧ Omega m ≤ 2 := by
  have h₀ := log_pos_base hx
  have hh : 0 < H x := by unfold H; linarith
  have hp : 0 < ((hits x).card:ℝ) := lt_trans (by positivity) hc
  obtain ⟨m,hm⟩ := card_pos.mp (by exact_mod_cast hp : 0 < (hits x).card)
  obtain ⟨hm,hω⟩ := mem_filter.mp hm
  obtain ⟨_,hl,hu⟩ := mem_filter.mp hm
  exact ⟨m,hl,hu,hω⟩

end Ptwo
