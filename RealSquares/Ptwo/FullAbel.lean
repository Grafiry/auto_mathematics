import Ptwo.FullKernel

/-!
# Abel summation in logarithmic coordinates

Integrate the contribution of d from log d to r. The cumulative
function includes d at its left endpoint. In particular d = 1 is
present on the full interval, including the degenerate case r = 0.
-/

noncomputable section
open Real MeasureTheory Finset
open scoped Interval
namespace Ptwo.Full

def piece (k c r : ℝ) (d : ℕ) :=
  (Set.Ici (log d)).indicator (fun t => 1/(d.totient:ℝ) * rate k c r t)

variable {k c r t : ℝ} {d : ℕ}

theorem piece_int (hc : 0 ≤ c) (hr : 0 ≤ r) (k : ℝ) (d : ℕ) :
    IntervalIntegrable (piece k c r d) volume 0 r := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hr]
  exact ((rate_cont hc k r).const_mul _).integrableOn_Icc.indicator measurableSet_Ici

theorem piece_eval (hc : 0 ≤ c) (hr : 0 ≤ r) (k : ℝ) (hd : d ∈ support r) :
    (∫ t in (0:ℝ)..r, piece k c r d t) =
      weight k c r d - (1/(d.totient:ℝ))*kernel k c r r := by
  have hd' := support_pos hd
  have hd₀ : 0 ≤ log d := log_nonneg (by exact_mod_cast hd')
  have hd₁ : log d ≤ r := (log_le_iff_le_exp (by exact_mod_cast hd')).mpr (mem_support.mp hd).2
  have he : Set.Icc (0:ℝ) r ∩ Set.Ici (log d) = Set.Icc (log d) r := by
    ext t
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨hd₀.trans h.1,h.2⟩,h.1⟩⟩
  rw [intervalIntegral.integral_of_le hr,← integral_Icc_eq_integral_Ioc,piece,
    setIntegral_indicator measurableSet_Ici,he,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hd₁, intervalIntegral.integral_const_mul,integral_rate hc,
    mul_sub,weight]

theorem piece_sum (k c : ℝ) (ht : t ≤ r) :
    ∑ d ∈ support r, piece k c r d t = raw (exp t) * rate k c r t := by
  calc
    _ = ∑ d ∈ support t, piece k c r d t := by
      symm
      refine sum_subset (support_mono ht) fun d hd hdt => ?_
      have hd' := support_pos hd
      have hn : log d > t := lt_of_not_ge fun he =>
        hdt (mem_support.mpr ⟨(mem_support.mp hd).1,
          (log_le_iff_le_exp (by exact_mod_cast hd')).mp he⟩)
      exact Set.indicator_of_notMem (show t ∉ Set.Ici (log d) from not_le.mpr hn) _
    _ = _ := by
      change _ = (∑ d ∈ support t, 1/(d.totient:ℝ)) * _
      rw [sum_mul]
      refine sum_congr rfl fun d hd => ?_
      have hd' := support_pos hd
      have he := (log_le_iff_le_exp (by exact_mod_cast hd' : 0 < (d:ℝ))).mpr (mem_support.mp hd).2
      exact Set.indicator_of_mem (show t ∈ Set.Ici (log d) from he) _

theorem cumulative_int (hc : 0 ≤ c) (hr : 0 ≤ r) (k : ℝ) :
    IntervalIntegrable (fun t => raw (exp t) * rate k c r t) volume 0 r := by
  have hs := IntervalIntegrable.sum (support r) (fun d _ => piece_int hc hr k d)
  refine IntervalIntegrable.congr ?_ hs
  intro t ht
  rw [Set.uIoc_of_le hr] at ht
  rw [Finset.sum_apply]
  exact piece_sum k c ht.2

theorem abel (hc : 0 ≤ c) (hr : 0 ≤ r) (k : ℝ) :
    F k c r = raw (exp r) * kernel k c r r +
      ∫ t in (0:ℝ)..r, raw (exp t) * rate k c r t := by
  have he : (∫ t in (0:ℝ)..r, raw (exp t)*rate k c r t) =
      ∫ t in (0:ℝ)..r, ∑ d ∈ support r, piece k c r d t := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le hr] at ht
    exact (piece_sum k c ht.2).symm
  rw [he, intervalIntegral.integral_finsetSum (fun d _ => piece_int hc hr k d)]
  change _ = (∑ d ∈ support r, 1/(d.totient:ℝ)) * _ + _
  rw [sum_mul,← sum_add_distrib,F,Gram.G]
  refine sum_congr rfl fun d hd => ?_
  rw [piece_eval hc hr k hd,add_sub_cancel]

end Ptwo.Full
