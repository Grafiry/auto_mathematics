import SqrtBound.Count

/-! The restriction on the positive shifts is retained in the outer count.
We count divisors of q-ws, and isolate the exact equality ws=q separately. -/

noncomputable section
open Finset Classical
namespace RootSieve
namespace Frame
variable (s : Frame) {q : ℕ}

def eligibleSet (A : Finset Triple) (q : ℕ) :=
  A.filter fun u => eligible s.H u.2.1 u.2.2 q

private def residual (q z : ℕ) (w : ℤ) := ((q:ℤ) - w*z).natAbs

private lemma small_residual (hT : 4 ≤ s.T) (hq : (q:ℝ) ≤ s.T) {z : ℕ}
    (hz : (z:ℝ) ≤ 2*s.R) {w : ℤ} (hw : w ∈ Icc (-(s.H:ℤ)) (s.H:ℤ)) :
    (residual q z w:ℝ) ≤ s.T^8 := by
  have h₀ : w.natAbs ≤ s.H := by
    obtain ⟨ha,hb⟩ := mem_Icc.mp hw
    omega
  have h₁ : (w.natAbs:ℝ) ≤ s.T := (Nat.cast_le.mpr h₀).trans (s.Hle.trans s.h_le_T)
  have h₂ : (z:ℝ) ≤ 2*s.T := hz.trans (by gcongr; exact s.r_le_T)
  have h₃ : residual q z w ≤ q + w.natAbs*z := by
    simpa only [residual,Int.natAbs_natCast, Int.natAbs_mul] using
      Int.natAbs_sub_le (q:ℤ) (w*z)
  refine (Nat.cast_le.mpr h₃).trans ?_
  push_cast
  have h := s.Tpos
  calc
    _ ≤ s.T + s.T*(2*s.T) := by gcongr
    _ ≤ s.T^3 := by nlinarith [mul_nonneg (sq_nonneg s.T) (sub_nonneg.mpr hT)]
    _ ≤ _ := pow_le_pow_right₀ s.T1.le (by decide)

private lemma residual_repr {r z : ℕ} (h : eligible s.H r z q) (h₀ : ¬z ∣ q) :
    ∃ w ∈ Icc (-(s.H:ℤ)) (s.H:ℤ), r ∈ (residual q z w).divisors := by
  obtain ⟨a,ha,b,hb,h⟩ := h
  refine ⟨(a:ℤ)-b, mem_Icc.mpr (by omega), Nat.mem_divisors.mpr ⟨?_,?_⟩⟩
  · apply Int.natCast_dvd.mp
    have h := h.dvd
    push_cast at h
    rw [show (q:ℤ) - ((a:ℤ)-b)*z = b*z+q-a*z by ring]
    exact h
  · intro hx
    have hz := Int.natAbs_eq_zero.mp hx
    apply h₀
    apply Int.natCast_dvd_natCast.mp
    rw [sub_eq_zero.mp hz]
    exact dvd_mul_left _ _

variable {A : Finset Triple} {Y : ℝ}

private lemma count_nonzero (hA : s.Good A) (hT : 4 ≤ s.T)
    (hq : (q:ℝ) ≤ s.T) (hY : 1 ≤ Y) (hd : DivBudget s.T Y)
    (he : ∀ u ∈ A, eligible s.H u.2.1 u.2.2 q) (hn : ∀ u ∈ A, ¬u.2.2 ∣ q) :
    (A.card:ℝ) ≤ 24*s.D*s.R*s.H₀*Y := by
  let J := upto (4*s.D) ×ˢ (upto (2*s.R) ×ˢ Icc (-(s.H:ℤ)) (s.H:ℤ))
  let P (i : ℕ × ℕ × ℤ) (u : Triple) : Prop := u.1 = i.1 ∧ u.2.2 = i.2.1 ∧
    u.2.1 ∈ (residual q i.2.1 i.2.2).divisors
  have hs : ∀ u ∈ A, ∃ i ∈ J, P i u := by
    intro u hu
    obtain ⟨w,hw,hr⟩ := s.residual_repr (he u hu) (hn u hu)
    obtain ⟨hd,hz⟩ := mem_product.mp (s.valid_box (hA u hu))
    exact ⟨(u.1,u.2.2,w), mem_product.mpr ⟨hd,mem_product.mpr ⟨(mem_product.mp hz).2,hw⟩⟩,
      rfl,rfl,hr⟩
  have hR := s.Rpos
  have hb : ∀ i ∈ J, ((A.filter (P i)).card:ℝ) ≤ Y := by
    intro i hi
    have hsub : (A.filter (P i)).card ≤ (residual q i.2.1 i.2.2).divisors.card := by
      apply card_le_card_of_injOn (fun u => u.2.1)
      · exact fun u hu => (mem_filter.mp hu).2.2.2
      · intro u hu v hv heq
        obtain ⟨h₁,h₂,_⟩ := (mem_filter.mp hu).2
        obtain ⟨h₃,h₄,_⟩ := (mem_filter.mp hv).2
        exact Prod.ext (h₁.trans h₃.symm) (Prod.ext heq (h₂.trans h₄.symm))
    apply (Nat.cast_le.mpr hsub).trans
    by_cases hz : residual q i.2.1 i.2.2 = 0
    · simpa [hz] using (zero_le_one.trans hY)
    obtain ⟨hz',hw⟩ := mem_product.mp (mem_product.mp hi).2
    have hsz : (i.2.1:ℝ) ≤ 2*s.R :=
      (Nat.cast_le.mpr (mem_Icc.mp hz').2).trans (Nat.floor_le (by positivity))
    exact hd _ hz (s.small_residual hT hq hsz hw)
  refine (card_cover A J P hs hb).trans ?_
  simp only [J,card_product,Nat.cast_mul,card_signed]
  have hy := zero_le_one.trans hY
  have hw : 2*(s.H:ℝ)+1 ≤ 3*s.H₀ := by linarith only [s.Hle,s.H₁]
  calc
    _ ≤ 4*(s.D:ℝ)*(2*s.R*(3*s.H₀))*Y := by
      gcongr <;> apply upto_card <;> positivity
    _ = _ := by ring

private lemma count_equal (hA : s.Good A) (hq : 1 ≤ q) (hq' : (q:ℝ) ≤ s.T)
    (hd : DivBudget s.T Y) (he : ∀ u ∈ A, u.2.2 ∣ q) :
    (A.card:ℝ) ≤ 8*s.D*s.R*s.H₀*Y := by
  have hy : (q.divisors.card:ℝ) ≤ Y := hd q (by omega)
    (hq'.trans (le_self_pow₀ s.T1.le (by decide)))
  have hR := s.Rpos
  have hsub : A ⊆ upto (4*s.D) ×ˢ (upto (2*s.R) ×ˢ q.divisors) := by
    intro u hu
    obtain ⟨ha,hb⟩ := mem_product.mp (s.valid_box (hA u hu))
    exact mem_product.mpr ⟨ha,mem_product.mpr ⟨(mem_product.mp hb).1,
      Nat.mem_divisors.mpr ⟨he u hu, by omega⟩⟩⟩
  apply (Nat.cast_le.mpr (card_le_card hsub)).trans
  simp only [card_product,Nat.cast_mul]
  have hy₀ : 0 ≤ Y := (Nat.cast_nonneg _).trans hy
  calc
    _ ≤ 4*(s.D:ℝ)*(2*s.R*Y) := by gcongr <;> apply upto_card <;> positivity
    _ = 8*s.D*s.R*1*Y := by ring
    _ ≤ _ := by gcongr; exact s.H₁

theorem count_eligible (hA : s.Good A) (hT : 4 ≤ s.T)
    (hq : 1 ≤ q) (hq' : (q:ℝ) ≤ s.T) (hY : 1 ≤ Y) (hd : DivBudget s.T Y) :
    ((s.eligibleSet A q).card:ℝ) ≤ 32*s.ρ*s.C*Y := by
  let E := s.eligibleSet A q
  have hE : s.Good E := fun u hu => hA _ (mem_filter.mp hu).1
  rw [s.ρ_eq]
  rcases le_total 1 (s.H₀/s.R) with h|h
  · rw [min_eq_left h]
    have := s.Cpos
    calc
      _ ≤ 16*s.C := s.card_triples hE
      _ = 16*1*s.C*1 := by ring
      _ ≤ _ := by gcongr; norm_num
  · rw [min_eq_right h]
    let P (u : Triple) := u.2.2 ∣ q
    have h₁ := s.count_equal (A := E.filter P) (fun _ hu => hE _ (mem_filter.mp hu).1)
      hq hq' hd (fun _ hu => (mem_filter.mp hu).2)
    have h₂ := s.count_nonzero (A := E.filter fun u => ¬P u) (fun _ hu => hE _ (mem_filter.mp hu).1)
      hT hq' hY hd (fun _ hu => (mem_filter.mp (mem_filter.mp hu).1).2)
      (fun _ hu => (mem_filter.mp hu).2)
    have hR := s.Rpos
    change (E.card:ℝ) ≤ _
    rw [← card_filter_add_card_filter_not P, Nat.cast_add, s.C_DR]
    apply (add_le_add h₁ h₂).trans_eq
    field_simp
    ring
end Frame
end RootSieve
