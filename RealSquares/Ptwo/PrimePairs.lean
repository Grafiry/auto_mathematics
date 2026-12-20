import Ptwo.Buthe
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
  · exact ⟨⟨3,by norm_num,by decide,by decide⟩,⟨5,by norm_num,by decide,by decide⟩⟩
  · exact ⟨⟨7,by norm_num,by decide,by decide⟩,⟨11,by norm_num,by decide,by decide⟩⟩
  · exact ⟨⟨13,by norm_num,by decide,by decide⟩,⟨17,by norm_num,by decide,by decide⟩⟩
  · exact ⟨⟨23,by norm_num,by decide,by decide⟩,⟨29,by norm_num,by decide,by decide⟩⟩
  · exact ⟨⟨31,by norm_num,by decide,by decide⟩,⟨37,by norm_num,by decide,by decide⟩⟩
  · exact ⟨⟨43,by norm_num,by decide,by decide⟩,⟨53,by norm_num,by decide,by decide⟩⟩
  · exact ⟨⟨59,by norm_num,by decide,by decide⟩,⟨67,by norm_num,by decide,by decide⟩⟩
  · exact ⟨⟨73,by norm_num,by decide,by decide⟩,⟨83,by norm_num,by decide,by decide⟩⟩
  · exact ⟨⟨97,by norm_num,by decide,by decide⟩,⟨101,by norm_num,by decide,by decide⟩⟩
  · exact ⟨⟨113,by norm_num,by decide,by decide⟩,⟨127,by norm_num,by decide,by decide⟩⟩
  · exact ⟨⟨137,by norm_num,by decide,by decide⟩,⟨149,by norm_num,by decide,by decide⟩⟩
  · exact ⟨⟨157,by norm_num,by decide,by decide⟩,⟨173,by norm_num,by decide,by decide⟩⟩
  · exact ⟨⟨191,by norm_num,by decide,by decide⟩,⟨197,by norm_num,by decide,by decide⟩⟩
  · exact ⟨⟨211,by norm_num,by decide,by decide⟩,⟨227,by norm_num,by decide,by decide⟩⟩
  · exact ⟨⟨241,by norm_num,by decide,by decide⟩,⟨257,by norm_num,by decide,by decide⟩⟩
  · exact ⟨⟨277,by norm_num,by decide,by decide⟩,⟨293,by norm_num,by decide,by decide⟩⟩
  · exact ⟨⟨307,by norm_num,by decide,by decide⟩,⟨331,by norm_num,by decide,by decide⟩⟩
  · exact ⟨⟨347,by norm_num,by decide,by decide⟩,⟨367,by norm_num,by decide,by decide⟩⟩
  · exact ⟨⟨383,by norm_num,by decide,by decide⟩,⟨401,by norm_num,by decide,by decide⟩⟩
  · exact ⟨⟨421,by norm_num,by decide,by decide⟩,⟨443,by norm_num,by decide,by decide⟩⟩
  · exact ⟨⟨463,by norm_num,by decide,by decide⟩,⟨487,by norm_num,by decide,by decide⟩⟩
  · exact ⟨⟨509,by norm_num,by decide,by decide⟩,⟨541,by norm_num,by decide,by decide⟩⟩
  · exact ⟨⟨557,by norm_num,by decide,by decide⟩,⟨577,by norm_num,by decide,by decide⟩⟩
  · exact ⟨⟨601,by norm_num,by decide,by decide⟩,⟨631,by norm_num,by decide,by decide⟩⟩
  · exact ⟨⟨653,by norm_num,by decide,by decide⟩,⟨677,by norm_num,by decide,by decide⟩⟩
  · exact ⟨⟨709,by norm_num,by decide,by decide⟩,⟨733,by norm_num,by decide,by decide⟩⟩
  · exact ⟨⟨757,by norm_num,by decide,by decide⟩,⟨787,by norm_num,by decide,by decide⟩⟩
  · exact ⟨⟨821,by norm_num,by decide,by decide⟩,⟨853,by norm_num,by decide,by decide⟩⟩
  · exact ⟨⟨877,by norm_num,by decide,by decide⟩,⟨907,by norm_num,by decide,by decide⟩⟩
  · exact ⟨⟨937,by norm_num,by decide,by decide⟩,⟨967,by norm_num,by decide,by decide⟩⟩
  · exact ⟨⟨997,by norm_num,by decide,by decide⟩,⟨1031,by norm_num,by decide,by decide⟩⟩
  · exact ⟨⟨1061,by norm_num,by decide,by decide⟩,⟨1091,by norm_num,by decide,by decide⟩⟩
  · exact ⟨⟨1123,by norm_num,by decide,by decide⟩,⟨1163,by norm_num,by decide,by decide⟩⟩
  · exact ⟨⟨1193,by norm_num,by decide,by decide⟩,⟨1229,by norm_num,by decide,by decide⟩⟩
  · exact ⟨⟨1277,by norm_num,by decide,by decide⟩,⟨1297,by norm_num,by decide,by decide⟩⟩
  · exact ⟨⟨1361,by norm_num,by decide,by decide⟩,⟨1373,by norm_num,by decide,by decide⟩⟩

end Ptwo
