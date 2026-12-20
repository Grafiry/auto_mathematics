import SqrtBound.Off
import SqrtBound.Reduce
import SqrtBound.Amp
open RootSieve
#print ReciprocalBound
#print AmplitudeBound
#print MeanBound
#print OffBound
#check RootSieve.offBound_of_meanBound
#print axioms Off.weight_pair_le
#print axioms Off.mass_interval
#print axioms Off.trivial_rootMean
#print axioms Off.rough_le
#print axioms Off.coarse_loss_le
#print axioms Off.short_le
#print axioms Off.transform
#print axioms Off.error_le
#print axioms Off.lead_le
#print axioms RootSieve.offBound_of_meanBound
example : ReciprocalBound → AmplitudeBound → MeanBound → OffBound := offBound_of_meanBound
theorem combinedReduction (hr : ReciprocalBound) (hm : MeanBound) : SBound :=
  sBound_of_offBound (offBound_of_meanBound hr amplitudeBound hm)
#print axioms combinedReduction
