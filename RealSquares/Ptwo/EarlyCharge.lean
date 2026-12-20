import Ptwo.EarlyMoment

/-! From the Schur row to a square-root cell price. -/
noncomputable section
open Finset Real
namespace Ptwo.Early
open Gram Pack

def beta : ℝ := 0.999999
def lamsqrt : ℝ := 1.00000603
lemma beta_pos : 0 < beta := by norm_num [beta]
lemma lam_ub : lam ≤ lamsqrt^2 := by norm_num [lamsqrt,lam]

lemma drift_one {J G P a A w U t D : ℝ}
    (hj : 0 < J) (hg : 0 < G) (ht : 0 < t) (hw : 0 < w)
    (hu : 0 < U) (hu' : U ≤ 1) (hj' : J/G ≤ U) (hp : 0 ≤ P)
    (hA : sqrt t * a ≤ A) (hq : A - sqrt t*lamsqrt*w ≤ P)
    (hb : lamsqrt - a * (1-U) / w ≤ D) (hD : 0 ≤ D) :
    max (A*(1/G)-P/J) 0 ≤ sqrt t*w*D/(G*U) := by
  have h₁ : P/(G*U) ≤ P/J := div_le_div_of_nonneg_left hp hj
    ((div_le_iff₀ hg).mp hj' |>.trans_eq (mul_comm _ _))
  apply max_le _ (by positivity)
  apply (sub_le_sub_left h₁ _).trans
  have hd := (div_le_iff₀ hg).mp hj'
  have h₂ : lamsqrt*w - a*(1-U) ≤ w*D := by
    have h : lamsqrt-D ≤ a*(1-U)/w := by linarith only [hb]
    linarith only [(le_div_iff₀ hw).mp h]
  rw [sub_le_iff_le_add,← add_div]
  rw [le_div_iff₀ (mul_pos hg hu)]
  rw [show A*(1/G)*(G*U)=A*U by field_simp]
  linarith only [hq,mul_le_mul_of_nonneg_left h₂ (Real.sqrt_nonneg t),
    mul_le_mul_of_nonneg_right hA (sub_nonneg.mpr hu')]

lemma charge_one {j G t w U g0 a e E D : ℝ} (_hj : 0 < j)
    (hg : 0 < G) (ht : 0 < t) (hw : 0 < w) (hu : 0 < U)
    (hj' : j/G ≤ U) (hb : 0 < g0) (hG : beta*t*g0 ≤ G)
    (hE : E < 1) (he : e ≤ E) (ha : 0 ≤ a) (hd : a ≤ sqrt t*w*D/(G*U)) :
    j*a^2/(1-e) ≤ w^2 * (D^2/(U*(1-E))/(beta*g0)) := by
  have hep : 0 < 1-E := sub_pos.mpr hE
  have hop : 0 < 1-e := sub_pos.mpr (he.trans_lt hE)
  have hβ := beta_pos
  have hu' : j ≤ U*G := (div_le_iff₀ hg).mp hj'
  calc
    _ ≤ (U*G)*(sqrt t*w*D/(G*U))^2/(1-E) := by gcongr
    _ = w^2*D^2*t/(U*(1-E)*G) := by
      rw [div_pow,mul_pow,mul_pow,sq_sqrt ht.le]
      field_simp
    _ ≤ w^2*D^2*t/(U*(1-E)*(beta*t*g0)) := by gcongr
    _ = _ := by field_simp

variable {S Q : Finset ℕ} {g : ℕ → ℝ} {ρ : ℝ → ℝ} {t z d pmin A : ℝ}
  {q : ℕ} {w : ℝ}
variable (h : Dickman ρ) (u : Input S Q g (cumulative ρ) (beta*t) t z d pmin)
include u

lemma penalty_le (hr : Rosser23) (ha : AxlerProduct) (h₃ : 3 ≤ q)
    (hw : w ∈ Set.Icc (leftRoot t q) (rightRoot t q)) :
    A - sqrt t*lamsqrt*w ≤ penalty A q := by
  have h₁ : 2 < (q:ℝ) := by exact_mod_cast (show 2 < q from h₃)
  have ht := u.tp
  have hp := (root_pos ht _).trans_le hw.1
  have hq : T q ≤ t*w^2 := by
    have hr' := pow_le_pow_left₀ (root_pos ht _).le hw.1 2
    rw [leftRoot,sq_sqrt (lpos ht q).le,l,div_le_iff₀' ht] at hr'
    exact hr'
  have hs : sqrt (log q) ≤ sqrt t * lamsqrt * w := by
    have hl : 0 < lamsqrt := by norm_num [lamsqrt]
    rw [sqrt_le_iff, mul_pow,mul_pow,sq_sqrt ht.le]
    refine ⟨by positivity, (Product.log_le hr ha h₁).trans ?_⟩
    exact (mul_le_mul lam_ub hq (T_pos _).le (sq_nonneg _)).trans_eq (by ring)
  exact (sub_le_sub_left hs A).trans (le_max_left _ _)

include h
theorem cell_charge (hr : Rosser23) (ha : AxlerProduct) (hq : q ∈ Q) (h₃ : 3 ≤ q)
    (hw : w ∈ Set.Icc (leftRoot t q) (rightRoot t q))
    {a U g₀ E D : ℝ} (ha₀ : sqrt t*a ≤ A)
    (hu : 0 < U) (hu' : U ≤ 1) (hu₀ : jUpper (cumulative ρ) z d w ≤ U)
    (he : eta (cumulative ρ) z d pmin w ≤ E) (he' : E < 1)
    (hg : 0 < g₀) (hg' : g₀ ≤ cumulative ρ z)
    (hd : 0 ≤ D) (hd' : lamsqrt - a*(1-U)/w ≤ D) :
    Row.extra A (1/G S g) (J S g) (nload S Q g (cumulative ρ) (beta*t) t z) q ≤
      w^2*(D^2/(U*(1-E))/(beta*g₀)) := by
  have hw' := (root_pos u.tp q).trans_le hw.1
  have hG := G_pos u.data
  have hj := (ratio_le u hq hw).trans hu₀
  have hm : beta*t*g₀ ≤ G S g :=
    (mul_le_mul_of_nonneg_left hg' u.bp.le).trans_eq u.mass.symm
  apply charge_one (u.jp _ hq) hG u.tp hw' hu hj hg hm he' ((load_le h u hq hw).trans he)
    (le_max_right _ _)
  exact drift_one (u.jp _ hq) hG u.tp hw' hu hu' hj (le_max_right _ _) ha₀
    (penalty_le u hr ha h₃ hw) hd' hd

end Ptwo.Early
