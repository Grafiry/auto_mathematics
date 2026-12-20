import SqrtBound.Mean
import SqrtBound.Sieve
import SqrtBound.Initial
import SqrtBound.Off
import SqrtBound.Amp
import SqrtBound.Reduce
import SqrtBound.VDC

/-! The theorem for every sufficiently large real argument and its limsup
form. The four parameters are conventional independent literature inputs. -/

open Filter
namespace RootSieve

theorem bilinear (hV : VD.Vandehey12) (hR : DoubleLargeSieve) : BilinearBound :=
  bilinearBound_of_sBound (sBound_of_offBound
    (offBound_of_meanBound (reciprocalBound_of_vandehey hV) amplitudeBound
      (meanBound_of_double hR)))

theorem prime_count_eventually (hI : Sieve.IwaniecUpper) (hM : Sieve.MertensProduct)
    (hV : VD.Vandehey12) (hR : DoubleLargeSieve) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ z : ℝ in atTop,
      ((Nat.primeCounting ⌊z + Real.sqrt z⌋₊ : ℝ) - Nat.primeCounting ⌊z⌋₊) *
        Real.log z / Real.sqrt z ≤ 3 + ε :=
  sieveTransferEventual hI hM (bilinear hV hR)

theorem square_root_interval (hI : Sieve.IwaniecUpper) (hM : Sieve.MertensProduct)
    (hV : VD.Vandehey12) (hR : DoubleLargeSieve) :
    limsup (fun z : ℝ =>
      ((Nat.primeCounting ⌊z + Real.sqrt z⌋₊ : ℝ) - Nat.primeCounting ⌊z⌋₊) *
        Real.log z / Real.sqrt z) atTop ≤ (3:ℝ) :=
  sieveTransferUpper hI hM (bilinear hV hR)

end RootSieve
