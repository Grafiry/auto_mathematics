import Ptwo.EarlyDiscount
import Ptwo.EarlySum

/-! Simultaneous strategies for the intermediate marked primes. -/
noncomputable section
open Finset Real
namespace Ptwo.Early
open Gram Fixed Calc

variable {v : Run} {x Z : ℝ} {p : ℕ} {ρ : ℝ → ℝ}

theorem choose_one (hr : Rosser23) (ha : AxlerProduct) (hD : Dickman ρ)
    (h : Valid v x Z) (hp : p ∈ Repeat.marks x Z) :
    ∃ (A : Finset ℕ) (y : ℕ → ℝ) (d : ℝ), High.Permit x Z p A y ∧ 0 ≤ d ∧
      cost x p A y ≤ eg⁻¹*(1/Pack.l (L x) p - 1)/p + d/p ∧
      ∀ s : ℝ, ∀ i < v.n, Touch v x p (outer v i) (outer v (i+1)) s →
        d ≤ value (outerDisc v i) := by
  obtain ⟨A,g,M⟩ := mark_exists h hr ha hD hp
  obtain ⟨y,_,hy,_,_,hm,_⟩ := exact_duality M.data (sqrt_nonneg (L x-log p))
  refine ⟨A,y,debit x p A g y,M.usable hy,le_max_right _ _,?_,?_⟩
  · rw [← add_div]
    apply (M.bill_le y).trans
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    unfold debit
    exact sub_le_iff_le_add'.mp (le_max_left _ _)
  · intro s i hi hs
    exact M.discount_bound hr ha hD (mk_band M hr ha hi hs) hm

theorem result (hr : Rosser23) (ha : AxlerProduct) (hD : DickmanLaw)
    {v : Run} {x Z : ℝ} (h : Valid v x Z) : Result v x Z := by
  classical
  obtain ⟨ρ,hρ⟩ := hD
  have hc : ∀ p : ℕ, ∃ (A : Finset ℕ) (y : ℕ → ℝ) (d : ℝ),
      p ∈ Repeat.marks x Z → High.Permit x Z p A y ∧ 0 ≤ d ∧
        cost x p A y ≤ eg⁻¹*(1/Pack.l (L x) p - 1)/p + d/p ∧
        ∀ s : ℝ, ∀ i < v.n, Touch v x p (outer v i) (outer v (i+1)) s →
          d ≤ value (outerDisc v i) := by
    intro p
    by_cases hp : p ∈ Repeat.marks x Z
    · obtain ⟨A,y,d,hd⟩ := choose_one hr ha hρ h hp
      exact ⟨A,y,d,fun _ => hd⟩
    · exact ⟨∅,fun _ => 0,0,fun h' => (hp h').elim⟩
  choose A y d ho using hc
  exact ⟨A,y,fun p hp => (ho p hp).1,summary h hr ha (fun p => cost x p (A p) (y p)) d
    (fun p hp => (ho p hp).2.1) (fun p hp => (ho p hp).2.2.1) (fun p hp => (ho p hp).2.2.2)⟩

end Ptwo.Early
