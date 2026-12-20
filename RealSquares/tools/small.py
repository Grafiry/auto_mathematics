"""Choose 72 small primes. Lean proves every generated assertion."""
from math import isqrt
from pathlib import Path
def choose(a,b):
    return next(p for p in range(a+1,b) if all(p%k for k in range(2,isqrt(p)+1)))
s='''import Ptwo.Buthe
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime

/-! Small prime witnesses. Each inequality and each primality proof
is checked in the kernel. Regenerate with tools/small.py. -/
noncomputable section
namespace Ptwo

lemma finite_pairs (k : ℕ) (hk : 1 ≤ k) (hk' : k ≤ 36) :
    (∃ p : ℕ, p.Prime ∧ k*(k+1) < p ∧ p < (k+1)^2) ∧
    (∃ p : ℕ, p.Prime ∧ (k+1)^2 < p ∧ p < (k+1)*(k+2)) := by
  interval_cases k
'''
for k in range(1,37):
    a,b,c=k*(k+1),(k+1)**2,(k+1)*(k+2)
    s+=f'  · exact ⟨⟨{choose(a,b)},by norm_num,by decide,by decide⟩,⟨{choose(b,c)},by norm_num,by decide,by decide⟩⟩\n'
s+='\nend Ptwo\n'
(Path(__file__).resolve().parents[1]/'Ptwo/PrimePairs.lean').write_text(s)
