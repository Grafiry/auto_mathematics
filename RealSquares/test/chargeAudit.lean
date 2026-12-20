import Ptwo.Charge
open Ptwo Ptwo.Charge

#print Ptwo.Omega
#print Ptwo.Charge.Plan
#print Ptwo.Charge.Valid
#print Ptwo.Charge.total
#print Ptwo.Charge.charge
#print Ptwo.MassBound
#check Ptwo.Charge.pointwise
#check Ptwo.Charge.tail_le
#check Ptwo.Charge.quantitative_of_total
#print axioms Ptwo.Charge.first_exists
#print axioms Ptwo.Charge.later_mark
#print axioms Ptwo.Charge.pointwise
#print axioms Ptwo.Charge.multiples_card
#print axioms Ptwo.Charge.reciprocal_tail
#print axioms Ptwo.Charge.cof_card
#print axioms Ptwo.Charge.square_cover
#print axioms Ptwo.Charge.tail_le
#print axioms Ptwo.Charge.charge_cost
#print axioms Ptwo.Charge.count_normalized
#print axioms Ptwo.Charge.panel_loss
#print axioms Ptwo.Charge.quantitative_of_total
example (hmass : MassBound) {x ell Z : ℝ} {P : Plan} (hx : 1 ≤ x)
    (hl : 14 ≤ L x) (hle : L x ≤ ell) (heh : ell ≤ L x + 3/8)
    (hv : Valid ell Z P) (hcost : 0.005 < ell - total x ell Z P) :
    H x / (210 * L x) < ((hits x).card:ℝ) :=
  quantitative_of_total hmass hx hl hle heh hv hcost
