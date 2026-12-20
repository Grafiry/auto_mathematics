import SqrtBound.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! Affine exponent bookkeeping for Sections 4 and 7.
The inequalities are universal in the exponents, including equality at v = 0.
No vertex enumeration, rational rounding, or computational hypotheses. -/

noncomputable section
namespace RootSieve

structure Exps where
  η : ℝ
  b : ℝ
  Δ : ℝ
  g : ℝ
  σ : ℝ
  hη : 0 < η
  hη' : η < 1 / 100
  hb : b ≤ 1/3 - 6*η
  hΔ : η ≤ Δ
  hΔ' : Δ ≤ b
  hg : 0 ≤ g
  hg' : g ≤ b
  hσ : 0 ≤ σ
  hκ : 0 ≤ 2*b - Δ - g - σ

namespace Exps
variable (p : Exps)
def t := 1 - p.η
def m := p.t - p.Δ
def h := p.b - p.Δ
def r := p.b - p.g
def c := 2*p.b - p.g
def κ := 2*p.b - p.Δ - p.g - p.σ
def f := 2 - p.t - p.σ
def l := p.f - p.m
def j := min p.g p.Δ
def w := p.g - p.j
def ρ := p.j - p.Δ
def E₀ := 2*p.b + 1 - 3*p.t / 2
def rough := p.E₀ - p.Δ - p.g - p.σ/2
def E := p.E₀ - p.g - p.j - 3*p.σ/2
def u := 1/3 - 6*p.η - p.b
def v := p.rough + p.η/4
def q := 2*p.E₀ + p.η
def A₁ := p.f + p.q - (p.κ + p.c + p.l)
def A₂ := 2*p.κ - (p.f + p.q)

theorem m_lower : 2/3 + 5*p.η ≤ p.m := by
  unfold m t; linarith only [p.hb, p.hΔ']
theorem m_upper : p.m ≤ 1 - 2*p.η := by
  unfold m t; linarith only [p.hΔ]
theorem h_nonneg : 0 ≤ p.h := sub_nonneg.mpr p.hΔ'
theorem r_nonneg : 0 ≤ p.r := sub_nonneg.mpr p.hg'
theorem j_nonneg : 0 ≤ p.j := le_min p.hg (p.hη.le.trans p.hΔ)
theorem w_eq : p.w = max 0 (p.h - p.r) := by
  unfold w j h r
  rcases le_total p.g p.Δ with h | h
  · rw [min_eq_left h, max_eq_left (by linarith)]
    ring
  · rw [min_eq_right h, max_eq_right (by linarith)]
    ring
theorem ρ_eq : p.ρ = min 0 (p.h - p.r) := by
  unfold ρ j h r
  rcases le_total p.g p.Δ with h | h
  · rw [min_eq_left h, min_eq_right (by linarith)]
    ring
  · rw [min_eq_right h, min_eq_left (by linarith)]
    ring

theorem κ_eq : p.κ = p.h + p.r - p.σ := by unfold κ h r; ring
theorem f_eq : p.f = 2 + p.κ - (p.m + p.c) := by unfold f κ m c; ring
theorem f_large : 1/3 + 14*p.η ≤ p.f - p.κ := by
  rw [p.f_eq]; unfold c; linarith only [p.m_upper, p.hb, p.hg]
theorem f_lower : 1/3 + 14*p.η ≤ p.f := by
  have hh : 0 ≤ p.κ := p.hκ
  linarith only [p.f_large, hh]
theorem e₀_upper : p.E₀ ≤ 1/6 - 21*p.η/2 := by
  unfold E₀ t; linarith only [p.hb]
theorem rough_eq : p.c + 2*p.h + p.f/2 - (p.m + 2*p.b) = p.rough := by
  unfold c h f m rough E₀; ring
theorem easy (hv : p.v < 0) : p.rough < -p.η/4 := by unfold v at hv; linarith only [hv]
theorem error : p.rough - p.f ≤ -1/6 := by
  unfold rough; linarith only [p.e₀_upper, p.hΔ, p.hg, p.hσ, p.f_lower, p.hη]
/-- Even a bounded error for each reciprocal sum suffices. -/
theorem error_weak : p.rough - p.f/2 ≤ -18*p.η := by
  unfold rough; linarith only [p.e₀_upper, p.hΔ, p.hg, p.hσ, p.f_lower, p.hη]

theorem u_nonneg : 0 ≤ p.u := sub_nonneg.mpr p.hb
theorem e₀_decomp :
    p.E₀ = p.v + (p.Δ-p.η) + p.g + p.σ/2 + 3*p.η/4 := by
  unfold v rough; ring
theorem margin_r :
    p.κ - p.r = 29*p.η/2 + 3*p.u + 2*p.v + p.Δ + 2*p.g := by
  unfold κ r u v rough E₀ t; ring
theorem margin_q :
    p.κ - p.q = 57*p.η/2 + 6*p.u + 2*p.v + p.Δ + p.g := by
  unfold κ q u v rough E₀ t; ring
theorem hard_r (hv : 0 ≤ p.v) : p.r + p.η ≤ p.κ := by
  linarith only [p.margin_r, p.u_nonneg, hv, p.hΔ, p.hg, p.hη]
theorem hard_q (hv : 0 ≤ p.v) : p.q + p.η ≤ p.κ := by
  linarith only [p.margin_q, p.u_nonneg, hv, p.hΔ, p.hg, p.hη]
theorem q_lower (hv : 0 ≤ p.v) : 5*p.η/2 ≤ p.q := by
  unfold q; linarith only [p.e₀_decomp, hv, p.hΔ, p.hg, p.hσ]

theorem main_eq : p.c + p.l + p.κ + p.w - (p.f/2 + 2*p.b) = p.E := by
  unfold c l κ w E E₀ m f; ring
theorem A₁_eq : p.A₁ = 3*p.η + 2*p.g + p.σ := by
  unfold A₁ q E₀ κ c l f m t; ring
theorem A₂_eq : p.A₂ = -5*p.η - 2*p.Δ - 2*p.g - p.σ := by
  unfold A₂ q E₀ κ f t; ring
theorem A₁_pos : 0 ≤ p.A₁ := by
  linarith only [p.A₁_eq, p.hη, p.hg, p.hσ]
theorem A₂_neg : p.A₂ ≤ 0 := by
  linarith only [p.A₂_eq, p.hη, p.hg, p.hΔ, p.hσ]

theorem first_eq : 2*p.E - p.q = -p.η - 2*p.g - 2*p.j - 3*p.σ := by
  unfold E q; ring
theorem second_eq :
    2*p.E + (p.ρ-p.κ+p.A₁)/2 =
      -27*p.η/2 - 3*p.u - p.g/2 - 3*p.j/2 - 2*p.σ := by
  rw [p.A₁_eq]; unfold E ρ κ u E₀ t; ring
theorem first : 2*p.E - p.q ≤ -p.η := by
  linarith only [p.first_eq, p.hg, p.j_nonneg, p.hσ]
theorem second : 2*p.E + (p.ρ-p.κ+p.A₁)/2 ≤ -27*p.η/2 := by
  linarith only [p.second_eq, p.u_nonneg, p.hg, p.j_nonneg, p.hσ]
end Exps
end RootSieve
