import Ptwo.CellMassProfile

/-!
# A finite positive linear extension on a cell

gain n a f b r is the portion with one or more cell entries and at
most n entries. Every integration consumes at least a units of budget.
The denominator is clamped only to give a globally continuous formula
outside the interval of integration.
-/

noncomputable section
open Finset MeasureTheory
namespace Ptwo.CellMass

def gain : ℕ → ℝ → (ℝ → ℝ) → ℝ → ℝ → ℝ
  | 0, _, _, _, _ => 0
  | n+1, a, f, b, r => ∫ s in a..b, (f (r-s) + gain n a f s (r-s)) / max a s

variable {f g : ℝ → ℝ} {a b r : ℝ}

theorem gain_continuous (ha : 0 < a) (hf : Continuous f) (n : ℕ) :
    Continuous (fun z : ℝ × ℝ => gain n a f z.1 z.2) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    let k := fun (z : ℝ × ℝ) (s : ℝ) => (f (z.2-s) + gain n a f s (z.2-s)) / max a s
    have hk : Continuous (Function.uncurry k) := by
      have hr : Continuous (fun p : (ℝ × ℝ) × ℝ => p.1.2-p.2) :=
        continuous_fst.snd.sub continuous_snd
      exact ((hf.comp hr).add (ih.comp₂ continuous_snd hr)).div
        (continuous_const.max continuous_snd) fun p => (ha.trans_le (le_max_left a p.2)).ne'
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hk continuous_fst

theorem gain_cont (ha : 0 < a) (hf : Continuous f) (n : ℕ) (b : ℝ) :
    Continuous (gain n a f b) :=
  (gain_continuous ha hf n).comp₂ continuous_const continuous_id

theorem gain_int (ha : 0 < a) (hf : Continuous f) (n : ℕ) (b r : ℝ) :
    IntervalIntegrable (fun s => (f (r-s) + gain n a f s (r-s)) / max a s) volume a b := by
  have hr : Continuous (fun s : ℝ => r-s) := continuous_const.sub continuous_id
  exact (((hf.comp hr).add ((gain_continuous ha hf n).comp₂ continuous_id hr)).div
    (continuous_const.max continuous_id)
      (fun s => (ha.trans_le (le_max_left a s)).ne')).intervalIntegrable a b

theorem gain_nonneg (ha : 0 < a) (hab : a ≤ b) (hf : ∀ t, 0 ≤ f t) (n : ℕ) (r : ℝ) :
    0 ≤ gain n a f b r := by
  induction n generalizing b r with
  | zero => exact le_rfl
  | succ n ih =>
    rw [gain]
    exact intervalIntegral.integral_nonneg hab fun s hs =>
      div_nonneg (add_nonneg (hf _) (ih hs.1 _)) (ha.le.trans (le_max_left _ _))

theorem gain_mono (ha : 0 < a) (hab : a ≤ b) (hf : Continuous f) (hg : Continuous g)
    (hfg : ∀ t ≤ r-a, f t ≤ g t) (n : ℕ) :
    gain n a f b r ≤ gain n a g b r := by
  induction n generalizing b r with
  | zero => exact le_rfl
  | succ n ih =>
    rw [gain, gain]
    refine intervalIntegral.integral_mono_on hab (gain_int ha hf n b r)
      (gain_int ha hg n b r) fun s hs => ?_
    have hle : r-s ≤ r-a := sub_le_sub_left hs.1 r
    refine div_le_div_of_nonneg_right (add_le_add (hfg _ hle) ?_)
      (ha.le.trans (le_max_left _ _))
    exact ih hs.1 (fun t ht => hfg t (ht.trans ((sub_le_self _ ha.le).trans hle)))

theorem gain_mul (n : ℕ) (a : ℝ) (f : ℝ → ℝ) (b r c : ℝ) :
    gain n a (fun t => c*f t) b r = c*gain n a f b r := by
  induction n generalizing b r with
  | zero => simp [gain]
  | succ n ih =>
    rw [gain, gain, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ => ?_
    rw [ih, ← mul_add, mul_div_assoc]

theorem gain_sum (ha : 0 < a) (I : Finset ℕ) (f : ℕ → ℝ → ℝ)
    (hf : ∀ i ∈ I, Continuous (f i)) (n : ℕ) (b r : ℝ) :
    gain n a (fun t => ∑ i ∈ I, f i t) b r = ∑ i ∈ I, gain n a (f i) b r := by
  induction n generalizing b r with
  | zero => simp [gain]
  | succ n ih =>
    simp only [gain]
    rw [← intervalIntegral.integral_finsetSum (fun i hi => gain_int ha (hf i hi) n b r)]
    refine intervalIntegral.integral_congr fun s _ => ?_
    rw [ih, ← sum_add_distrib, div_eq_mul_inv, sum_mul]
    exact sum_congr rfl fun i _ => (div_eq_mul_inv _ _).symm

theorem gain_bound (ha : 0 < a) (hab : a ≤ b) (hf : Continuous f) {C : ℝ} (hC : 0 ≤ C)
    (hfC : ∀ t ≤ r-a, f t ≤ C) (n : ℕ) : gain n a f b r ≤ (b-a)/a * C := by
  induction n generalizing b r with
  | zero => exact mul_nonneg (div_nonneg (sub_nonneg.mpr hab) ha.le) hC
  | succ n ih =>
    rw [gain]
    calc
      _ ≤ ∫ _s in a..b, C/a := by
        refine intervalIntegral.integral_mono_on hab (gain_int ha hf n _ _)
          (continuous_const.intervalIntegrable _ _) fun s hs => ?_
        rw [max_eq_right hs.1]
        have hs₀ := ha.trans_le hs.1
        have hle : r-s ≤ r-a := sub_le_sub_left hs.1 r
        have hrec := ih (r:=r-s) hs.1 (fun _ ht => hfC _ (ht.trans
          ((sub_le_self _ ha.le).trans hle)))
        exact (div_le_div_of_nonneg_right (add_le_add (hfC _ hle) hrec) hs₀.le).trans_eq
          (by field_simp; ring)
      _ = _ := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring

end Ptwo.CellMass
