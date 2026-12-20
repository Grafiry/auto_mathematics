import Ptwo.Cells

/-! The prime-product estimates in this file use inclusive real endpoints.
The absolute error for the left limit is recovered without a prime gap
argument or a table of primes. -/
noncomputable section
open Real Filter
open scoped Topology
namespace Ptwo

/-- Rosser and Schoenfeld (1962), (4.10), restricted to x ≥ 2. -/
def Rosser23 : Prop :=
  ∀ x : ℝ, 2 ≤ x → x ≤ 10^8 →
    log x < closedT x ∧ closedT x < log x + 2 / Real.sqrt x

def merr (u : ℝ) := 1/(20*u^3)+3/(16*u^4)

/-- Axler, Proposition 9, (6.2) and the exponential inequality in its proof,
using the tail estimate at the end of page 19. We restrict to x ≥ 5·10^7. -/
def AxlerProduct : Prop :=
  ∀ x : ℝ, 50000000 ≤ x →
    (1 - merr (log x)) * closedT x ≤ log x ∧
    log x ≤ closedT x * Real.exp (merr (log x) + 1.02/((x-1)*log x))

def lam : ℝ := 1.00001205

namespace Product

private lemma log_shift {u x : ℝ} (hu : 17.95 ≤ u) (hx : 50000000 ≤ x) :
    let E := merr u + 1.02/((x-1)*u)
    0 ≤ E ∧ E ≤ 0.000011 ∧ u * E ≤ 0.00019 := by
  have h₁ : 0 < u := by linarith
  have h₂ : 0 < x-1 := by linarith
  have h₃ : u * (merr u + 1.02/((x-1)*u)) ≤ 0.00019 := by
    unfold merr
    calc
      _ = 1/(20*u^2)+3/(16*u^3) + 1.02/(x-1) := by field_simp
      _ ≤ 1/(20*17.95^2)+3/(16*17.95^3) + 1.02/(50000000-1:ℝ) := by gcongr
      _ ≤ _ := by norm_num
  intro E
  have he : 0 ≤ E := by unfold E merr; positivity
  refine ⟨he,?_,h₃⟩
  exact le_of_mul_le_mul_left (a := u) (h₃.trans (by linarith only [hu])) h₁

theorem large_closed (ha : AxlerProduct) {x : ℝ} (hx : 50000000 ≤ x)
    (hl : 17.95 ≤ log x) :
    |closedT x - log x| ≤ 0.0002 ∧ log x ≤ lam * closedT x := by
  let u := log x
  let E := merr u + 1.02/((x-1)*u)
  let v := closedT x
  have hu : 0 < u := by unfold u; linarith
  have hv : 0 < v := by
    have : 0 < eg := eg_pos
    apply mul_pos (by positivity : 0 < eg⁻¹)
    exact Finset.prod_pos fun _ hp => zero_lt_one.trans (factor_gt (Nat.mem_primesLE.mp hp).2)
  have hc : merr u ≤ E := le_add_of_nonneg_right
    (div_nonneg (by norm_num) (mul_nonneg (by linarith) hu.le))
  obtain ⟨hE,hE',hE''⟩ := log_shift hl hx
  change E ≤ _ at hE'
  change 0 ≤ E at hE
  have hq : 0 < 1-E := by linarith only [hE']
  obtain ⟨h₁,h₂⟩ := ha x hx
  have hs : (1-E)*v ≤ u :=
    (mul_le_mul_of_nonneg_right (sub_le_sub_left hc 1) hv.le).trans h₁
  have hs' : u*(1-E) ≤ v := by
    rw [← le_div_iff₀ hq]
    exact h₂.trans ((mul_le_mul_of_nonneg_left
      (Real.exp_bound_div_one_sub_of_interval hE (show E < 1 by linarith)) hv.le).trans_eq
      (by ring))
  constructor
  · change |v-u| ≤ _
    apply abs_le.mpr
    constructor
    · change u*E ≤ _ at hE''
      linarith only [hE'',hs']
    · change u*E ≤ _ at hE''
      apply le_of_mul_le_mul_left _ hq
      linarith only [hs,hE',hE'']
  · change u ≤ lam*v
    have h : 1 ≤ lam*(1-E) := by unfold lam; linarith only [hE']
    have hp : 0 ≤ lam := by unfold lam; norm_num
    nlinarith only [mul_le_mul_of_nonneg_left hs' hp, mul_le_mul_of_nonneg_left h hu.le]

lemma exp18lo : 50000000 < exp 18 := by
  rw [show (18:ℝ) = (↑(18:ℕ):ℝ)*1 by norm_num, exp_nat_mul]
  exact lt_of_lt_of_le (by norm_num : (50000000:ℝ) < 2.71^18)
    (pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9]) _)
lemma exp18hi : exp 18 ≤ (10:ℝ)^8 := by
  rw [show (18:ℝ) = (↑(18:ℕ):ℝ)*1 by norm_num, exp_nat_mul]
  exact le_trans (pow_le_pow_left₀ (exp_pos _).le exp_one_lt_d9.le 18) (by norm_num)

lemma approach {x : ℝ} (hx : 2 < x) :
    ∀ᶠ y : ℝ in 𝓝[<] x, 2 < y ∧ y < x ∧ closedT y = T x := by
  have hx' : 0 ≤ x := by linarith
  have ht : (⌈x⌉₊:ℝ)-1 < x := by linarith [Nat.ceil_lt_add_one hx']
  filter_upwards [Ioo_mem_nhdsLT hx,Ioo_mem_nhdsLT ht] with y hy hy'
  refine ⟨hy.1,hy.2,?_⟩
  have he : Nat.primesLE ⌊y⌋₊ = below x := by
    ext p
    rw [mem_primesLE_real (by linarith [hy.1]),mem_below]
    refine and_congr_left' ⟨fun hp => hp.trans_lt hy.2,fun hp => ?_⟩
    have hh : (p:ℝ)+1 ≤ ⌈x⌉₊ := by exact_mod_cast (Nat.lt_ceil.mpr hp)
    linarith only [hh,hy'.1]
  rw [closedT,T,he]

lemma large_open (ha : AxlerProduct) {x : ℝ} (hl : exp 18 ≤ x) :
    |T x - log x| ≤ 0.0002 ∧ log x ≤ lam * T x := by
  have hx := exp18lo.trans_le hl
  have hp : 0 < x := by linarith
  have ht : Tendsto Real.log (𝓝[<] x) (𝓝 (Real.log x)) :=
    (Real.continuousAt_log hp.ne').continuousWithinAt
  have hh : ∀ᶠ y : ℝ in 𝓝[<] x, |T x-log y| ≤ 0.0002 ∧ log y ≤ lam*T x := by
    have h : exp 17.95 < x := (exp_lt_exp.mpr (by norm_num : (17.95:ℝ)<18)).trans_le hl
    filter_upwards [approach (by linarith : 2 < x), Ioo_mem_nhdsLT hx,
      Ioo_mem_nhdsLT h] with y hy hy' he
    rw [← hy.2.2]
    exact large_closed ha hy'.1.le ((le_log_iff_exp_le (by linarith [hy.1])).mpr he.1.le)
  exact ⟨le_of_tendsto (tendsto_const_nhds.sub ht).abs (hh.mono fun _ h => h.1),
    le_of_tendsto ht (hh.mono fun _ h => h.2)⟩

lemma small_open (hr : Rosser23) {x : ℝ} (hx : 2 < x) (hl : x ≤ 10^8) :
    log x ≤ T x ∧ T x ≤ log x + 2 / Real.sqrt x := by
  have hp : 0 < x := by linarith
  have ht : Tendsto Real.log (𝓝[<] x) (𝓝 (Real.log x)) :=
    (Real.continuousAt_log hp.ne').continuousWithinAt
  have hs : Tendsto Real.sqrt (𝓝[<] x) (𝓝 (Real.sqrt x)) :=
    Real.continuous_sqrt.continuousWithinAt
  have hh : ∀ᶠ y : ℝ in 𝓝[<] x, log y ≤ T x ∧ T x ≤ log y + 2 / Real.sqrt y := by
    filter_upwards [approach hx] with y hy
    rw [← hy.2.2]
    obtain ⟨h₁,h₂⟩ := hr y hy.1.le (hy.2.1.le.trans hl)
    exact ⟨h₁.le,h₂.le⟩
  exact ⟨le_of_tendsto ht (hh.mono fun _ h => h.1),
    ge_of_tendsto (ht.add (tendsto_const_nhds.div hs (Real.sqrt_pos_of_pos hp).ne'))
      (hh.mono fun _ h => h.2)⟩

theorem log_le (hr : Rosser23) (ha : AxlerProduct) {x : ℝ} (hx : 2 < x) :
    log x ≤ lam*T x := by
  rcases le_total (exp 18) x with h|h
  · exact (large_open ha h).2
  · exact (small_open hr hx (h.trans exp18hi)).1.trans
      (le_mul_of_one_le_left (T_pos _).le (by unfold lam; norm_num))

end Product
end Ptwo
