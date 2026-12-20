import Ptwo.FinishPlan
import Ptwo.High
import Ptwo.Small

/-! Final reduction for every real log-height from 21.75 to infinity.
The middle-price implication and exact run values are explicit inputs
to be supplied by the other project modules. -/
noncomputable section
namespace Ptwo.Finish

theorem one_row (hrs : Rosser23) (ha : AxlerProduct) (hd : DickmanLaw)
    (hearly : EarlyImp) (hhigh : StrongHigh) {x : ℝ} (hx : 1 ≤ x) (hl : 21.75 ≤ L x)
    {r : Row} (hfit : Fit r x) (hr : ready r = true) (hex : Exact r)
    (hs : SmallWide.check r.upper r.massUpper r.extra = true) :
    H x / (210*L x) < ((hits x).card:ℝ) := by
  simp only [ready,Bool.and_eq_true,decide_eq_true_eq] at hr
  obtain ⟨⟨⟨⟨hchoose,hupper⟩,hpay⟩,hhi⟩,hbudget⟩ := hr
  have htest : Early.Calc.sumN (Early.Calc.bill r.run) r.run.n < Early.Calc.fail :=
    lt_of_eq_of_lt hex hpay
  obtain ⟨Z,hv⟩ := Choose.exists_valid hrs ha hx hl hfit.1 hfit.2 hchoose htest
  have ha' : T Z/L x ≤ (r.massUpper:ℝ)/1000000 :=
    (hv.hi.trans (Fixed.mono hupper)).trans_eq (High.micro_value _)
  obtain ⟨S₁,y₁,hsmall,hsum⟩ := SmallWide.group hrs ha hd hx hl (le_cutoff hv) hfit.2 ha' hs
  obtain ⟨S₂,y₂,he,hesum⟩ := hearly r.run x Z hv
  obtain ⟨S₃,y₃,hh,hhsum⟩ := high_panel hhigh hv hfit hhi
  exact reach_target (a:=⟨S₁,y₁⟩) (b:=⟨S₂,y₂⟩) (c:=⟨S₃,y₃⟩) hv
    ⟨hsmall,he,hh⟩ hsum hesum hhsum hex hbudget

theorem large_of_high (hrs : Rosser23) (ha : AxlerProduct) (hd : DickmanLaw)
    (hearly : EarlyImp) (hhigh : StrongHigh) (hbills : ExactRows) : Large := by
  intro x hx hl
  obtain ⟨r,hr,hfit⟩ := select_row hl
  exact one_row hrs ha hd hearly hhigh hx hl hfit
    (List.all_eq_true.mp allReady r hr) (exactByRow hbills r hr) (smallChecks r hr)

theorem large (hrs : Rosser23) (ha : AxlerProduct) (hd : DickmanLaw)
    (hR : Full.RamareAkhilesh) (hearly : EarlyImp) (hbills : ExactRows) : Large :=
  large_of_high hrs ha hd hearly (High.results hrs ha hR) hbills

end Ptwo.Finish
