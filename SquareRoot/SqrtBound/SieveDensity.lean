import SqrtBound.SieveInputs

/-! Verifying both of Iwaniec's density estimates and the Mertens normalization. -/

noncomputable section
open Filter
open scoped BigOperators Topology
namespace RootSieve.Sieve

lemma one_le_Q (w : ℝ) : 1 ≤ Q w := by
  apply Finset.one_le_prod
  intro p hp
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (mem_smallPrimes.mp hp).2.one_lt
  have h0 : 0 < 1 - 1 / (p : ℝ) := sub_pos.mpr ((div_lt_one (by linarith)).mpr hp1)
  rw [invFactor, ← one_div (1 - 1 / (p : ℝ)), le_div_iff₀ h0, one_mul]
  exact sub_le_self _ (by positivity)

lemma Q_pos (w : ℝ) : 0 < Q w := zero_lt_one.trans_le (one_le_Q w)

lemma productDensity (hM : MertensProduct) : ∃ K : ℝ, 1 < K ∧ ProductDensity K := by
  obtain ⟨C, hC, hQ⟩ := hM
  have hE := gammaExp_pos
  let K := 2 + 2*C*(1+C) / gammaExp
  have hK : 1 < K := by unfold K; linarith [show 0 < 2*C*(1+C) / gammaExp by positivity]
  refine ⟨K, hK, ?_⟩
  intro w y hw hwy
  have hl : 0 < Real.log w := Real.log_pos (by linarith)
  have hr : 1 ≤ Real.log y / Real.log w :=
    (one_le_div hl).mpr (Real.log_le_log (by linarith) hwy.le)
  have hq := Q_pos w
  have he : gammaExp * Real.log w ≤ Q w + C := by
    linarith [(abs_le.mp (hQ w hw)).1]
  have haux : 2*C*Real.log w ≤ K * Q w := by
    have hle : Real.log w ≤ (1+C) * Q w / gammaExp := by
      rw [le_div_iff₀ hE]
      nlinarith [mul_le_mul_of_nonneg_left (one_le_Q w) hC.le]
    calc
      _ ≤ 2*C * ((1+C) * Q w / gammaExp) :=
        mul_le_mul_of_nonneg_left hle (by positivity)
      _ = (K-2)*Q w := by unfold K; ring
      _ ≤ _ := by nlinarith
  have hkq : 2*C ≤ K / Real.log w * Q w := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hl]
    exact haux
  have he' : Q y ≤ (Real.log y / Real.log w) * (Q w + 2*C) := by
    calc
      Q y ≤ gammaExp * Real.log y + C := by
        linarith [(abs_le.mp (hQ y (hw.trans hwy.le))).2]
      _ ≤ gammaExp * Real.log y + (Real.log y / Real.log w) * C := by
        exact add_le_add_right (le_mul_of_one_le_left hC.le hr) _
      _ = (Real.log y / Real.log w) * (gammaExp * Real.log w + C) := by
        field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (zero_le_one.trans hr)
  have hsub : smallPrimes w ⊆ smallPrimes y :=
    Nat.primesBelow_mono (Nat.ceil_mono hwy.le)
  apply (mul_le_mul_iff_left₀ hq).mp
  rw [show (∏ p ∈ smallPrimes y \ smallPrimes w, invFactor p) * Q w = Q y from
    Finset.prod_sdiff hsub, mul_assoc, add_mul, one_mul]
  exact he'.trans (mul_le_mul_of_nonneg_left (by linarith) (zero_le_one.trans hr))

private def telescope (p : ℕ) : ℝ := - (1 / ((p:ℝ)-1))

private lemma geom_eq_diff (p : ℕ) (hp : 2 ≤ p) :
    (∑' a : ℕ, (1 / (p : ℝ)) ^ (a+2)) = telescope (p+1) - telescope p := by
  have h2 : (2:ℝ) ≤ p := by exact_mod_cast hp
  have h1 : 0 < (p:ℝ)-1 := by linarith
  have h0 : 0 < (p:ℝ) := by linarith
  have hr : 1 / (p:ℝ) < 1 := by rw [div_lt_one h0]; linarith
  simp_rw [pow_add, tsum_mul_right, tsum_geometric_of_lt_one (by positivity) hr]
  unfold telescope
  rw [Nat.cast_add_one, add_sub_cancel_right, show (1:ℝ) - 1 / p = ((p:ℝ)-1) / p by field_simp]
  field_simp
  ring

lemma powerDensity : PowerDensity 6 := by
  intro w y hw hwy
  have h2 : (2:ℕ) ≤ ⌈w⌉₊ := by
    have : (2:ℝ) ≤ ↑⌈w⌉₊ := hw.trans (Nat.le_ceil w)
    exact_mod_cast this
  have hsub : smallPrimes y \ smallPrimes w ⊆ Finset.Ico ⌈w⌉₊ ⌈y⌉₊ := by
    intro p hp
    obtain ⟨hy, hw'⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨hpy, hprime⟩ := Nat.mem_primesBelow.mp hy
    exact Finset.mem_Ico.mpr ⟨le_of_not_gt fun hlt ↦
      hw' (Nat.mem_primesBelow.mpr ⟨hlt,hprime⟩), hpy⟩
  have hlog : 0 < Real.log (3*w) := Real.log_pos (by linarith)
  have hce : 0 < (⌈w⌉₊:ℝ)-1 := by linarith [Nat.le_ceil w]
  have hcy : 0 < (⌈y⌉₊:ℝ)-1 := by linarith [Nat.le_ceil y]
  calc
    _ ≤ ∑ p ∈ Finset.Ico ⌈w⌉₊ ⌈y⌉₊, ∑' a : ℕ, (1 / (p:ℝ)) ^ (a+2) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun p _ _ ↦ tsum_nonneg fun a ↦ by positivity)
    _ = ∑ p ∈ Finset.Ico ⌈w⌉₊ ⌈y⌉₊, (telescope (p+1) - telescope p) :=
      Finset.sum_congr rfl fun p hp ↦ geom_eq_diff p (h2.trans (Finset.mem_Ico.mp hp).1)
    _ = telescope ⌈y⌉₊ - telescope ⌈w⌉₊ :=
      Finset.sum_Ico_sub telescope (Nat.ceil_mono hwy.le)
    _ ≤ 1 / ((⌈w⌉₊:ℝ)-1) := by
      unfold telescope
      linarith [one_div_pos.mpr hcy]
    _ ≤ _ := by
      rw [div_le_div_iff₀ hce hlog]
      linarith [Nat.le_ceil w, Real.log_le_self (x := 3*w) (by linarith)]

lemma tendsto_mertens (hM : MertensProduct) :
    Tendsto (fun y ↦ Real.log y / Q y) atTop (𝓝 (gammaExp⁻¹)) := by
  obtain ⟨C, _, hQ⟩ := hM
  have hzero := Real.tendsto_log_atTop.const_div_atTop C
  have hmain : Tendsto (fun y ↦ Q y / Real.log y) atTop (𝓝 gammaExp) := by
    have lo : Tendsto (fun y ↦ gammaExp - C / Real.log y) atTop (𝓝 gammaExp) := by
      simpa using (tendsto_const_nhds (x := gammaExp)).sub hzero
    have hi : Tendsto (fun y ↦ gammaExp + C / Real.log y) atTop (𝓝 gammaExp) := by
      simpa using (tendsto_const_nhds (x := gammaExp)).add hzero
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lo hi
    · filter_upwards [eventually_ge_atTop (2:ℝ)] with y hy
      have hl : 0 < Real.log y := Real.log_pos (by linarith)
      rw [le_div_iff₀ hl, sub_mul, div_mul_cancel₀ _ hl.ne']
      linarith [(abs_le.mp (hQ y hy)).1]
    · filter_upwards [eventually_ge_atTop (2:ℝ)] with y hy
      have hl : 0 < Real.log y := Real.log_pos (by linarith)
      rw [div_le_iff₀ hl, add_mul, div_mul_cancel₀ _ hl.ne']
      linarith [(abs_le.mp (hQ y hy)).2]
  simpa only [inv_div] using hmain.inv₀ gammaExp_pos.ne'

end RootSieve.Sieve
