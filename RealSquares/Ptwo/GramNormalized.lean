import Ptwo.Gram

/-! The normalization and ordered double sum of the manuscript. -/

noncomputable section
open Finset
namespace Ptwo.Gram

variable {S Q : Finset ℕ} {g y a α : ℕ → ℝ} {A : ℝ}

def active (S Q : Finset ℕ) (g : ℕ → ℝ) := Q.filter (fun q => 0 < J S g q)

def normalized (S Q : Finset ℕ) (g : ℕ → ℝ) (A : ℝ) (α : ℕ → ℝ) :=
  2 * (∑ q ∈ Q, (A / G S g - penalty A q / J S g q) * α q) -
  (∑ q ∈ Q, q / J S g q * α q ^ 2) +
  (∑ q ∈ Q, α q)^2 / G S g -
  ∑ q ∈ Q, ∑ v ∈ Q with v ≠ q, Hpair S g q v / (J S g q * J S g v) * α q * α v

theorem active_data (h : Data S Q g) : Data S (active S Q g) g :=
  ⟨h.one,h.pos,fun q hq => h.prime q (mem_filter.mp hq).1⟩

theorem active_iff (h : Data S Q g) :
    Feasible S (active S Q g) A y ↔ Feasible S Q A y := by
  constructor
  · intro hf
    refine ⟨hf.1, fun q hq => ?_⟩
    by_cases hj : 0 < J S g q
    · exact hf.2 q (mem_filter.mpr ⟨hq,hj⟩)
    have he : S.filter (fun d => q ∣ d) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro d hd
      exact hj (J_pos h hq ⟨d, (mem_filter.mp hd).1, (mem_filter.mp hd).2⟩)
    rw [onePrime, he, sum_empty, mul_zero, sub_zero, hf.1]
    exact min_le_left _ _
  · exact fun hf => ⟨hf.1, fun q hq => hf.2 q (mem_filter.mp hq).1⟩

theorem normalized_eq (hj : ∀ q ∈ Q, 0 < J S g q)
    (he : ∀ q ∈ Q, α q = J S g q * a q) (A : ℝ) :
    normalized S Q g A α = dual S Q g A a := by
  have hl : ∑ q ∈ Q, (A/G S g - penalty A q/J S g q) * α q =
      ∑ q ∈ Q, delta S g A q * a q := by
    refine sum_congr rfl fun q hq => ?_
    rw [he q hq, delta, sub_mul, sub_mul,
      ← mul_assoc (penalty A q / J S g q), div_mul_cancel₀ _ (hj q hq).ne']
    ring
  have hd : ∑ q ∈ Q, q / J S g q * α q ^ 2 = ∑ q ∈ Q, q * J S g q * a q ^ 2 := by
    refine sum_congr rfl fun q hq => ?_
    have := hj q hq
    rw [he q hq]
    field_simp
  unfold normalized dual
  rw [hl, hd, sum_congr (f:=α) rfl he]
  congr 1
  refine sum_congr rfl fun q hq => sum_congr rfl fun v hv => ?_
  have hq₁ := hj q hq
  have hv₁ := hj v (mem_filter.mp hv).1
  rw [he q hq, he v (mem_filter.mp hv).1]
  field_simp

theorem normalized_duality (h : Data S Q g) (hA : 0 ≤ A) :
    ∃ y α : ℕ → ℝ, Feasible S Q A y ∧ Positive (active S Q g) α ∧
      obj S g y = A^2/G S g + normalized S (active S Q g) g A α ∧
      (∀ y', Feasible S Q A y' → obj S g y ≤ obj S g y') ∧
      (∀ β, Positive (active S Q g) β →
        normalized S (active S Q g) g A β ≤ normalized S (active S Q g) g A α) := by
  obtain ⟨y,a,hy,ha,he,hmin,hmax⟩ := exact_duality (active_data h) hA
  have hj : ∀ q ∈ active S Q g, 0 < J S g q := fun _ hq => (mem_filter.mp hq).2
  let α := fun q => J S g q * a q
  have hα := normalized_eq (a:=a) (α:=α) hj (fun _ _ => rfl) A
  refine ⟨y,α,(active_iff h).mp hy,fun q hq => mul_nonneg (hj q hq).le (ha q hq),
    by rw [hα, he], fun y' hy' => hmin y' ((active_iff h).mpr hy'), ?_⟩
  intro β hβ
  let b := fun q => β q / J S g q
  have hb : Positive (active S Q g) b :=
    fun q hq => div_nonneg (hβ q hq) (hj q hq).le
  have hβ' : ∀ q ∈ active S Q g, β q = J S g q * b q :=
    fun q hq => (mul_div_cancel₀ _ (hj q hq).ne').symm
  rw [normalized_eq hj hβ' A, hα]
  exact hmax b hb

end Ptwo.Gram
