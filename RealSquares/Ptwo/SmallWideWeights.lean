import Ptwo.SmallWideLocal
import Ptwo.SmallMarks
import Ptwo.CapacityBoost
import Ptwo.CellMass

/-!
# Wider small-prime weights from the deterministic cell mass

For odd primes the capacity check allows a larger radius. At p = 3
this radius can exceed the permitted upper bound for indices, but the
only squarefree indices using primes below three are 1 and 2.
-/

noncomputable section
open Real Finset
namespace Ptwo.SmallWide

def budget (x : ℝ) (p : ℕ) := (L x-lam*T p+1.19)/(2*lam)

def width (x : ℝ) (p : ℕ) := L x/T p - L x/right p

def z (x : ℝ) (p : ℕ) := budget x p / T p

def price (j : ℝ → ℝ) (x : ℝ) (p : ℕ) :=
  width x p * (1/(0.999999*j (z x p))-eg⁻¹)

variable {ρ : ℝ → ℝ} {x Z r R a : ℝ} {p d : ℕ}

theorem log_budget (x : ℝ) (p : ℕ) :
    2 * (lam * budget x p) = L x - lam*T p + 1.19 := by
  have := CellMass.lam_pos
  unfold budget
  field_simp

theorem budget_pos (hl : 21.75 ≤ L x) (ht : T p ≤ 0.19 * L x) :
    3 ≤ lam*budget x p ∧ 0 < budget x p := by
  have he := log_budget x p
  have h₁ : 3 ≤ lam*budget x p := by unfold lam at *; linarith
  exact ⟨h₁,pos_of_mul_pos_right (by linarith : 0 < lam*budget x p) CellMass.lam_pos.le⟩

private theorem d_le_two (hd : Squarefree d) (hs : ∀ q ∈ d.primeFactors, (q:ℝ) < 3) : d ≤ 2 := by
  have he : d.primeFactors ⊆ {2} := by
    intro q hq
    have h₁ : q < 3 := by exact_mod_cast hs q hq
    have h₂ := (Nat.mem_primeFactors.mp hq).1.two_le
    exact mem_singleton.mpr (by omega)
  have h := prod_dvd_prod_of_subset _ _ (fun i : ℕ => i) he
  rw [prod_singleton,Nat.prod_primeFactors_of_squarefree hd] at h
  exact Nat.le_of_dvd (by decide) h

theorem support_size (hrs : Rosser23) (ha : AxlerProduct) (hl : 21.75 ≤ L x)
    (hp₃ : 3 ≤ p) (hd : Squarefree d) (hs : ∀ q ∈ d.primeFactors, (q:ℝ) < p)
    (hR : (d:ℝ) ≤ exp (lam*budget x p)) :
    (d:ℝ) < exp (L x/2) := by
  rcases hp₃.eq_or_lt with hp|hp
  · subst p
    have h₁ : (d:ℝ) ≤ 2 := by exact_mod_cast d_le_two hd (by simpa using hs)
    exact h₁.trans_lt (by linarith only [add_one_le_exp (L x/2),hl])
  · have hp' : 4 ≤ (p:ℝ) := by exact_mod_cast (show 4 ≤ p from hp)
    have he : 1.19 < log p := by
      have hl₂ := log_le_log (by norm_num : (0:ℝ) < 4) hp'
      rw [show (4:ℝ) = 2^2 by norm_num,log_pow,Nat.cast_ofNat] at hl₂
      linarith only [log_two_gt_d9,hl₂]
    have hshift := Product.log_le hrs ha (by linarith only [hp'] : 2 < (p:ℝ))
    exact hR.trans_lt (exp_lt_exp.mpr (by linarith only [he,hshift,log_budget x p]))

theorem norm_le {j : ℝ → ℝ} {S : Finset ℕ} {g : ℕ → ℝ}
    (h : CellMass.Enclosure j a r 3 0.999999 R S g) (_hR : 0 < R) (y : ℕ → ℝ) :
    localNorm R 3 S y ≤ Gram.obj S g y := by
  refine sum_le_sum fun d hd => ?_
  have hp : 0 < (d.totient:ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero (h.sf d hd).ne_zero)
  have hu := h.dominated d hd
  refine le_trans ?_ (div_le_div_of_nonneg_left (sq_nonneg (y d)) (h.pos d hd) hu)
  rw [one_div,div_inv_eq_mul]
  exact le_of_eq (by ring)

theorem width_eq (hp : p.Prime) (x : ℝ) :
    width x p = L x / (T p*p) := by
  have ht := T_pos p
  have hp' := sub_pos.mpr (prime_gt hp)
  have hp₀ := zero_lt_one.trans (prime_gt hp)
  rw [width,right,factor]
  field_simp
  ring

theorem basic_eq (hp : p.Prime) (x : ℝ) : SmallMarks.basic x p = width x p * eg⁻¹ := by
  rw [SmallMarks.basic,width_eq hp,V]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem choose_odd (hrs : Rosser23) (ha : AxlerProduct) (h : Dickman ρ)
    (hx : 1 ≤ x) (hl : 21.75 ≤ L x) (hp : p.Prime) (hp₃ : 3 ≤ p)
    (ht : T p ≤ 0.19 * L x) :
    ∃ S y, SmallMarks.Permit x p S y ∧ cost x p S y ≤
      SmallMarks.basic x p + price (cumulative ρ) x p := by
  let R := exp (lam*budget x p)
  obtain ⟨hlam,hb⟩ := budget_pos hl ht
  have hR : exp 3 ≤ R := exp_le_exp.mpr hlam
  have hR₁ := (one_le_exp (by norm_num : (0:ℝ) ≤ 3)).trans hR
  have hR₀ := zero_lt_one.trans_le hR₁
  have he := Boost.scale_ineq hrs ha hx hl hp hp₃ hR₀ (by
    unfold R
    rw [log_exp]
    linarith only [log_budget x p])
  obtain ⟨S,g,hg⟩ := CellMass.measure h.profile hrs ha
    (by exact_mod_cast hp₃ : (3:ℝ) ≤ p) hb (by norm_num : (0:ℝ) ≤ 3)
    (by norm_num : (0:ℝ) < 0.999999) le_rfl hR₁ (by unfold R; rw [log_exp,add_zero])
    (Boost.bound h)
  obtain ⟨y,hy,ho,_⟩ := Gram.unconstrained hg.one hg.pos (sqrt_nonneg (L x))
  have hs : ∀ d ∈ S, Squarefree d ∧ (d:ℝ) ≤ R := fun d hd => ⟨hg.sf d hd,hg.size d hd⟩
  have hL : 0 ≤ L x := by linarith
  refine ⟨S,y,⟨?_,hy.symm ▸ sqrt_nonneg _,by rw [hy,sq_sqrt hL]⟩, ?_⟩
  · intro d hd
    exact ⟨hg.sf d hd,support_size hrs ha hl hp₃ (hg.sf d hd) (hg.support d hd)
      (hg.size d hd),fun q hq => Nat.cast_lt.mp (hg.support d hd q hq)⟩
  refine (Boost.local_bound hx hp.pos hR he hs y).trans ?_
  refine (div_le_div_of_nonneg_right (norm_le hg hR₀ y) (Nat.cast_nonneg _)).trans_eq ?_
  rw [ho,sq_sqrt hL,hg.mass, F,basic_eq hp, price, z, width_eq hp]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem choose_two (hx : 1 ≤ x) (hl : 21.75 ≤ L x) :
    ∃ S y, SmallMarks.Permit x 2 S y ∧ cost x 2 S y ≤ SmallMarks.basic x 2 + 0.000000001 := by
  have hr : 10 ≤ log (SmallMarks.radius x 2) := by
    have h := SmallMarks.radius_log hx Nat.prime_two
    rw [Nat.cast_ofNat] at h
    linarith only [h,hl,log_two_lt_d9]
  have hR₁ : 1 ≤ SmallMarks.radius x 2 :=
    (one_le_exp (by norm_num : (0:ℝ) ≤ 10)).trans ((le_log_iff_exp_le
      (SmallMarks.radius_pos hx Nat.prime_two)).mp hr)
  obtain ⟨y,hy,hcost⟩ := SmallMarks.select_weights localBound hx (by linarith)
    Nat.prime_two hr (mem_singleton_self 1) fun d hd => by
      rw [mem_singleton.mp hd]
      exact ⟨squarefree_one,by simpa using hR₁,by simp⟩
  rw [Nat.cast_ofNat] at hcost
  exact ⟨_,y,hy,hcost.trans (SmallMarks.two_price hx hl)⟩

end Ptwo.SmallWide
