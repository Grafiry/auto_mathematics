import Ptwo.HighAssemble

/-! Uniform packing interval for prime cells and pointwise comparisons
between the real cell coordinate and log p / L. -/
noncomputable section
open Real Finset
namespace Ptwo.High

def edgeLo : ℝ := 0.349995
def edgeHi : ℝ := 1.00001
def cell (x : ℝ) (p : ℕ) := Set.Icc (Pack.l (L x) p) (Pack.r (L x) p)

variable {x Z t : ℝ} {p : ℕ}

lemma mark_large (hl : 21.75 ≤ L x) (hp : p ∈ marks x) : (2000:ℝ) ≤ p := by
  obtain ⟨_,h,_⟩ := mem_slab.mp hp
  have h₀ := Bil.K.exp_lower 7 (by norm_num : (0:ℝ) ≤ 0.6125)
  norm_num at h₀
  refine le_trans ?_ h
  exact (show (2000:ℝ) ≤ Real.exp 7.6125 by norm_num;linarith).trans
    (Real.exp_le_exp.mpr (by linarith))

lemma cells (hrs : Rosser23) (hax : AxlerProduct) (hl : 21.75 ≤ L x) :
    Pack.Cells (marks x) (Pack.l (L x)) (Pack.r (L x)) edgeLo edgeHi := by
  have hl0 : 0 < L x := by linarith
  apply Pack.primeCells hl0 (by norm_num [edgeLo,edgeHi]) (fun p hp ↦ (mem_marks.mp hp).1)
  · intro p hp
    have h := Product.log_le hrs hax (show 2 < (p:ℝ) by linarith [mark_large hl hp])
    rw [Pack.l,le_div_iff₀ hl0]
    unfold lam at h
    unfold edgeLo
    linarith [(mem_marks.mp hp).2.1]
  · intro p hp
    obtain ⟨hpr,_,hu⟩ := mem_slab.mp hp
    have h := (Product.large_open hax (Real.exp_le_exp.mpr
      (show 18 ≤ L x by linarith))).1
    rw [Real.log_exp,abs_le] at h
    rw [Pack.r,div_le_iff₀ hl0]
    unfold edgeHi
    linarith [right_le_T hpr hu]

lemma open_log (hrs : Rosser23) (hax : AxlerProduct) {v : ℝ} (hv : 2 < v) :
    Real.log v ≤ T v + 0.0002 ∧
    T v ≤ Real.log v + (2 / Real.sqrt v + 0.0002) := by
  rcases le_total (Real.exp 18) v with h|h
  · have he := abs_le.mp (Product.large_open hax h).1
    constructor <;> linarith [show 0 ≤ 2/Real.sqrt v by positivity]
  · have he := Product.small_open hrs hv (h.trans Product.exp18hi)
    constructor <;> linarith [he.1,he.2]

lemma cell_log (hrs : Rosser23) (hax : AxlerProduct) (hl : 21.75 ≤ L x)
    (hp : p ∈ marks x) (ht : t ∈ cell x p) :
    Real.log p ≤ L x*t + 0.0002 ∧
    L x*t ≤ Real.log p + (if 52 ≤ L x then 0.0002 else 0.045) := by
  have hl0 : 0 < L x := by linarith
  have hp0 := mark_large hl hp
  have hp1 : 0 < (p:ℝ) := by linarith
  obtain ⟨hlo,hhi⟩ := ht
  rw [Pack.l,div_le_iff₀ hl0] at hlo
  rw [Pack.r,le_div_iff₀ hl0,← closed_prime (mem_marks.mp hp).1] at hhi
  constructor
  · linarith [(open_log hrs hax (show 2 < (p:ℝ) by linarith)).1]
  · have h₁ : Real.exp 18 ≤ (p:ℝ) → L x*t ≤ Real.log p + 0.0002 := by
      intro h
      have hlog := (Real.le_log_iff_exp_le hp1).mpr h
      have he := (Product.large_closed hax
        (Product.exp18lo.le.trans h) (by linarith : 17.95 ≤ Real.log p)).1
      linarith [(abs_le.mp he).2]
    split
    · rename_i h
      exact h₁ ((Real.le_log_iff_exp_le hp1).mp (by linarith [(mem_marks.mp hp).2.1]))
    · rcases le_total (Real.exp 18) (p:ℝ) with h|h
      · linarith [h₁ h]
      have hs : 2/Real.sqrt p ≤ 0.045 := by
        rw [div_le_iff₀ (by positivity)]
        linarith [Real.le_sqrt_of_sq_le (by linarith : (44.5:ℝ)^2 ≤ p)]
      have he := (hrs p (by linarith) (h.trans Product.exp18hi)).2
      linarith

theorem panels (hrs : Rosser23) (hax : AxlerProduct) (hx : 1 ≤ x)
    (hl : 21.75 ≤ L x) {π₀ : Policy} (hv : Valid x π₀) {I : Finset ℕ}
    {a b B : ℕ → ℝ} (hab : ∀ j ∈ I, a j ≤ b j) (hb : ∀ j ∈ I, 0 ≤ B j)
    (hcost : ∀ p ∈ marks x, ∀ t ∈ cell x p,
      ∃ j ∈ I, t ∈ Set.Icc (a j) (b j) ∧ quote Z (offer x π₀ p) ≤ t*B j) :
    ∃ (S : ℕ → Finset ℕ) (y : ℕ → ℕ → ℝ), Strategy x Z S y ∧
      (∑ p ∈ marks x, cost x p (S p) (y p)) ≤ ∑ j ∈ I, (b j-a j)*B j := by
  obtain ⟨S,y,hS,hA⟩ := assemble hax hx hl hv Z
  refine ⟨S,y,hS,hA.trans (Pack.panels (cells hrs hax hl) hab hb ?_)⟩
  intro p hp t ht
  obtain ⟨j,hj,hs,he⟩ := hcost p hp t ht
  exact ⟨j,hj,hs,Pack.charge_linear _ (mem_marks.mp hp).1 ht.2 (hb j hj) he⟩

end Ptwo.High
