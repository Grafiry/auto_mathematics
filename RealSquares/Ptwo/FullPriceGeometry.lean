import Ptwo.Full
import Ptwo.FullPriceCalc
import Ptwo.HighCells
import Ptwo.Row

/-!
# A rectangle of full-support prices

The upper coordinate of an odd-prime cell is bounded using the
inclusive prime-product estimate. Its left coordinate controls the
two-prime lower bound. The marked prime threshold is a real number.
-/

noncomputable section
open Real Finset Ptwo.Fixed
namespace Ptwo.FullPrice

variable {Z r y k c cv cup : ℝ}

theorem Regime.basic (h : Regime r k c cv cup) :
    0 ≤ r ∧ 0 ≤ k ∧ 0 ≤ c ∧ cv ≤ 1.185 ∧ 1.25 ≤ cup := by
  rcases h.2.2 with ⟨hr,rfl,rfl,hc,hu⟩|⟨hr,rfl,rfl,hc,hu⟩
  · refine ⟨by linarith,by norm_num,?_,hc.trans ?_,by linarith⟩
    · unfold rowConst; split_ifs <;> norm_num
    · unfold cubicCV; split_ifs <;> norm_num
  · exact ⟨by linarith,by norm_num,by norm_num,by linarith,hu⟩

theorem empty_price (hR : Full.RamareAkhilesh) (_hz : 37 ≤ Z) (hy : 0 ≤ y)
    (hp : Regime r k c cv cup) (hem : exp r < Z) :
    High.Priced Z r y k c (y/(r+cv)) := by
  have hq : High.qualified Z r = ∅ := by
    apply eq_empty_of_forall_notMem
    intro q hq
    obtain ⟨hd,_,hl⟩ := mem_filter.mp hq
    exact hem.not_ge (hl.trans (Full.mem_support.mp hd).2)
  obtain ⟨hr,hk,hc,_⟩ := hp.basic
  obtain ⟨w,hw,he,_⟩ := Gram.unconstrained (Full.one_mem hr)
    (fun _ hd => Full.weight_pos k hc hd) (sqrt_nonneg y)
  refine ⟨w,⟨hw,by simp [hq]⟩,?_⟩
  rw [he,sq_sqrt hy]
  exact div_le_div_of_nonneg_left hy (add_pos_of_nonneg_of_pos hr hp.1) (Full.regime_price hR hp)

structure Model where
  R : Rect
  Z : ℝ
  r : ℝ
  y : ℝ
  k : ℝ
  c : ℝ
  cv : ℝ
  cup : ℝ
  ram : Full.RamareAkhilesh
  rs : Rosser23
  ax : AxlerProduct
  z37 : 37 ≤ Z
  y0 : 0 ≤ y
  reg : Regime r k c cv cup
  cover : Covers R Z r y cv cup
  r3 : 3 ≤ r

namespace Model
variable (s : Model) {q v : ℕ}

def Q := High.qualified s.Z s.r
def sigma := s.r+s.cv
def err := 2/Real.sqrt s.Z+0.0002
def h := Pack.rightRoot s.sigma
def left := Pack.leftRoot s.sigma
def cell (q : ℕ) := Set.Icc (s.left q) (s.h q)
def alpha := Real.sqrt (s.y/s.sigma)
def U (q : ℕ) := s.sigma * (1-s.h q^2 + value s.R.a1)
def V (q v : ℕ) := max (s.r-log q-log v) 0

theorem sigma_pos : 0 < s.sigma := add_pos_of_nonneg_of_pos s.reg.basic.1 s.reg.1
theorem zpos : 0 < s.Z := by linarith only [s.z37]
theorem z1 : 1 < s.Z := by linarith only [s.z37]
theorem prime (hq : q ∈ s.Q) : Nat.Prime q := (mem_filter.mp hq).2.1
theorem zle (hq : q ∈ s.Q) : s.Z ≤ q := (mem_filter.mp hq).2.2
theorem qpos (hq : q ∈ s.Q) : 0 < (q:ℝ) := s.zpos.trans_le (s.zle hq)
theorem qlarge (hq : q ∈ s.Q) : 2 < (q:ℝ) := by linarith only [s.zle hq,s.z37]
theorem log_le (hq : q ∈ s.Q) : log q ≤ s.r :=
  (log_le_iff_le_exp (s.qpos hq)).mpr (Full.mem_support.mp (mem_filter.mp hq).1).2
theorem log_nonneg (hq : q ∈ s.Q) : 0 ≤ log q :=
  Real.log_nonneg (s.z1.le.trans (s.zle hq))
theorem q_T (hq : q ∈ s.Q) : log q ≤ T q + 0.0002 :=
  (High.open_log s.rs s.ax (s.qlarge hq)).1
theorem q_shift (hq : q ∈ s.Q) : log q ≤ lam*T q :=
  Product.log_le s.rs s.ax (s.qlarge hq)

theorem err_small : s.err ≤ 0.4 := by
  have hs : 6 ≤ Real.sqrt s.Z := le_sqrt_of_sq_le (by linarith only [s.z37])
  have he := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2) (by norm_num) hs
  unfold err
  linarith only [he]

theorem right_log (hq : q ∈ s.Q) : right q ≤ log q + s.err := by
  rw [← closed_prime (s.prime hq)]
  rcases le_total (exp 18) (q:ℝ) with hl|hl
  · have hlog := (le_log_iff_exp_le (s.qpos hq)).mpr hl
    have he := (abs_le.mp (Product.large_closed s.ax (Product.exp18lo.le.trans hl)
      (by linarith : 17.95 ≤ log q)).1).2
    unfold err
    linarith only [he,show 0 ≤ 2/Real.sqrt s.Z by positivity]
  · have he := (s.rs q (s.qlarge hq).le (hl.trans Product.exp18hi)).2
    have h := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2)
      (sqrt_pos.mpr s.zpos) (sqrt_le_sqrt (s.zle hq))
    unfold err
    linarith only [he,h]

theorem right_sigma (hq : q ∈ s.Q) : right q < s.sigma := by
  unfold sigma
  linarith only [s.right_log hq,s.log_le hq,s.err_small,s.cover.cv0]

theorem h_pos (hq : q ∈ s.Q) : 0 < s.h q :=
  Pack.root_pos' s.sigma_pos (s.prime hq)

theorem h_sq (hq : q ∈ s.Q) : s.h q^2 = right q/s.sigma :=
  sq_sqrt (Pack.rpos s.sigma_pos (s.prime hq)).le

theorem h_lt (hq : q ∈ s.Q) : s.h q < 1 :=
  (sqrt_lt (Pack.rpos s.sigma_pos (s.prime hq)).le zero_le_one).mpr
    (by rw [one_pow]; exact (div_lt_one s.sigma_pos).mpr (s.right_sigma hq))

theorem h_hi (hq : q ∈ s.Q) : s.h q ≤ value s.R.hi := by
  apply le_trans _ s.cover.hi
  apply sqrt_le_sqrt
  have h₀ := div_nonneg (T_pos s.Z).le (sub_pos.mpr s.z1).le
  exact le_min ((div_le_one s.sigma_pos).mpr (s.right_sigma hq).le)
    (div_le_div_of_nonneg_right (by
      have h := s.right_log hq
      unfold err at h
      linarith only [h,s.log_le hq,h₀]) s.sigma_pos.le)

theorem lo_left (hq : q ∈ s.Q) : value s.R.lo ≤ s.left q :=
  s.cover.lo.trans (sqrt_le_sqrt (div_le_div_of_nonneg_right (T_mono (s.zle hq)) s.sigma_pos.le))

theorem left_sq (q : ℕ) : s.left q^2 = T q / s.sigma :=
  sq_sqrt (Pack.lpos s.sigma_pos q).le

theorem cells {a b : ℝ} (ha : a ≤ value s.R.lo) (hb : value s.R.hi ≤ b) (hab : a ≤ b) :
    Pack.Cells s.Q s.left s.h a b :=
  Pack.rootCells s.sigma_pos hab (fun _ h => s.prime h)
    (fun _ h => ha.trans (s.lo_left h)) (fun _ h => (s.h_hi h).trans hb)

end Model
end Ptwo.FullPrice
