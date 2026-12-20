import Ptwo.Bil
import Ptwo.BilK
import Ptwo.Product
import Ptwo.FullSupport

/-! Lower reciprocal mass for a whole logarithmic block and the resulting
cost bound in the half-power norm. -/
noncomputable section
open Real Finset
open scoped BigOperators
namespace Ptwo.High

def width : ℝ := 0.68
def slab (u v : ℝ) := below (Real.exp v) \ below (Real.exp u)
def group (u : ℝ) := slab u (u+width)
def mass (u : ℝ) := ∑ p ∈ group u, 1/(p:ℝ)

variable {u v x r K : ℝ} {p : ℕ}

lemma width_pos : 0 < width := by norm_num [width]

lemma mem_slab : p ∈ slab u v ↔ p.Prime ∧ Real.exp u ≤ (p:ℝ) ∧ (p:ℝ) < Real.exp v := by
  rw [slab,mem_sdiff,mem_below,mem_below]
  exact ⟨fun h ↦ ⟨h.1.2,le_of_not_gt fun ht ↦ h.2 ⟨ht,h.1.2⟩,h.1.1⟩,
    fun h ↦ ⟨⟨h.2.2,h.1⟩,fun h' ↦ not_lt_of_ge h.2.1 h'.1⟩⟩

lemma mem_group : p ∈ group u ↔ p.Prime ∧ Real.exp u ≤ (p:ℝ) ∧
    (p:ℝ) < Real.exp (u+width) := mem_slab

lemma group_dyadic (hp : p ∈ group u) :
    p.Prime ∧ Real.exp u ≤ (p:ℝ) ∧ (p:ℝ) ≤ 2*Real.exp u := by
  obtain ⟨hp,hl,hh⟩ := mem_group.mp hp
  have he : Real.exp width ≤ 2 := (Real.le_log_iff_exp_le (by norm_num : (0:ℝ) < 2)).mp
    (by unfold width; linarith [Real.log_two_gt_d9])
  rw [Real.exp_add] at hh
  exact ⟨hp,hl,hh.le.trans (by rw [mul_comm];exact mul_le_mul_of_nonneg_right he (Real.exp_pos _).le)⟩

private lemma product_union (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    1 - (∏ p ∈ S, (1-1/(p:ℝ))) ≤ ∑ p ∈ S, 1/(p:ℝ) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hp ih =>
    have hs := fun q (hq : q ∈ S) ↦ hS q (mem_insert_of_mem hq)
    have hle : (∏ q ∈ S, (1-1/(q:ℝ))) ≤ 1 :=
      prod_le_one (fun q hq ↦ sub_nonneg.mpr
        ((div_le_one (by exact_mod_cast (hs q hq).pos : 0 < (q:ℝ))).mpr
          (by exact_mod_cast (hs q hq).one_le)))
        (fun q _ ↦ sub_le_self _ (by positivity))
    rw [prod_insert hp,sum_insert hp]
    have hle' := mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ 1/(p:ℝ))
    linarith [ih hs]

lemma mass_lower (hax : AxlerProduct) (hu : 100 ≤ u) : 0.65/(u+1) ≤ mass u := by
  have hs : below (Real.exp u) ⊆ below (Real.exp (u+width)) :=
    below_mono (Real.exp_le_exp.mpr (le_add_of_nonneg_right width_pos.le))
  have he : T (Real.exp u) =
      T (Real.exp (u+width)) * ∏ p ∈ group u, (1-1/(p:ℝ)) := by
    have hf : ∀ p ∈ group u, Ptwo.factor p * (1-1/(p:ℝ)) = 1 := by
      intro p hp
      have h := prime_gt (mem_group.mp hp).1
      have hp₀ : 0 < (p:ℝ) := by linarith
      have hp₁ : 0 < (p:ℝ)-1 := by linarith
      unfold Ptwo.factor
      field_simp
    have hprod := prod_eq_one hf
    rw [prod_mul_distrib] at hprod
    have hh : T (Real.exp (u+width)) =
        T (Real.exp u) * ∏ p ∈ group u, Ptwo.factor p := by
      unfold T
      rw [mul_assoc,mul_comm (∏ p ∈ below (Real.exp u), Ptwo.factor p)]
      exact congrArg (fun t ↦ eg⁻¹*t) (prod_sdiff hs).symm
    rw [hh,mul_assoc,hprod,mul_one]
  have h1 := (Product.large_open hax (Real.exp_le_exp.mpr
    (show 18 ≤ u by linarith))).1
  have h2 := (Product.large_open hax (Real.exp_le_exp.mpr
    (show 18 ≤ u+width by linarith [width_pos]))).1
  rw [Real.log_exp,abs_le] at h1 h2
  have hup : T (Real.exp (u+width)) ≤ u+1 := by
    unfold width at *
    linarith
  have hgap : 0.65 ≤ T (Real.exp (u+width)) - T (Real.exp u) := by
    unfold width at *
    linarith
  have hp := T_pos (Real.exp (u+width))
  calc
    _ ≤ 0.65 / T (Real.exp (u+width)) :=
      div_le_div_of_nonneg_left (by norm_num) hp hup
    _ ≤ 1 - ∏ p ∈ group u, (1-1/(p:ℝ)) := by
      rw [div_le_iff₀ hp]
      rw [he] at hgap
      linarith
    _ ≤ _ := product_union (group u) (fun p hp ↦ (mem_group.mp hp).1)

lemma half_identity (R c : ℝ) (S : Finset ℕ) (y : ℕ → ℝ) :
    Full.halfNorm R c S y = sqNorm S y + c * halfNorm R S y := by
  rw [Full.halfNorm,sqNorm,halfNorm,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro d _
  ring

theorem group_bound (hax : AxlerProduct) (hx : 1 ≤ x) (hu : 100 ≤ u) (hr : 0 ≤ r)
    (hk : 0 < K) (hK : KBound (Real.exp r) K)
    (hbudget : bilErrorSq (H x) (Real.exp u) (Real.exp r) K ≤ (0.13/(u+1))^2)
    (y : ℕ → ℝ) :
    (∑ p ∈ group u, cost x p (Full.support r) y) ≤
      Full.halfNorm (Real.exp r) 0.2 (Full.support r) y * mass u := by
  have he := bilinearHalfBound x (Real.exp u) (Real.exp r) K (group u) (Full.support r) y
    hx (Real.exp_pos _) (by rwa [Real.log_exp]) (Real.one_le_exp hr) hk hK
    (fun _ h ↦ group_dyadic h) (fun _ h ↦ Full.mem_support.mp h)
  have hb := (abs_le.mp he).2
  have h0 : 0 < u+1 := by linarith
  have hh : Real.sqrt (bilErrorSq (H x) (Real.exp u) (Real.exp r) K) ≤ 0.2*mass u := by
    calc
      _ ≤ 0.13/(u+1) := Real.sqrt_le_iff.mpr ⟨by positivity,hbudget⟩
      _ = 0.2*(0.65/(u+1)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mass_lower hax hu) (by norm_num)
  rw [half_identity]
  have h := mul_le_mul_of_nonneg_left hh
    (Bil.halfNorm_nonneg (Real.exp r) (Full.support r) y)
  unfold mass at *
  linarith only [hb,h]

end Ptwo.High
