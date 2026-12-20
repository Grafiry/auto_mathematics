import SqrtBound.Reduce
open RootSieve
#print OffBound
#print SBound
#check RootSieve.sBound_of_offBound
#print axioms Reduce.make_window
#print axioms Reduce.cauchy
#print axioms Reduce.expand_energy
#print axioms Reduce.energy_split
#print axioms Reduce.zero_count
#print axioms Reduce.card_bands
#print axioms Reduce.positive_reindex
#print axioms Reduce.positive_differences
#print axioms Reduce.positive_le
#print axioms Reduce.finite_bound
#print axioms RootSieve.sBound_of_offBound
example : OffBound → SBound := sBound_of_offBound
