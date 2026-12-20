import SqrtBound.MaskDefs

/-!
# Finite shifts and their common support (Section 5)

We may choose a translate of any block of consecutive inverse residues.
Averaging over the translate gives both a *lower* bound on the number of
shifts and, by subtracting two inverse residues, exactly the prescribed
criterion on differences. No division by an estimate for a sparse block
is necessary.
-/

noncomputable section
open Finset
namespace RootSieve.Mask

structure ShiftData (H K Q r s : ℕ) where
  shifts : Finset ℕ
  cut : Finset ℕ
  pos : 0 < shifts.card
  small : ∀ j ∈ shifts, j ≤ Q
  inside : cut ⊆ range (4*K+1)
  hit : ∀ j ∈ shifts, ∀ k : ℕ, k + j ≤ 4*K → mult H r s (k+j) ≠ 0 → k ∈ cut
  gap : ∀ j ∈ shifts, ∀ l ∈ shifts, j ≤ l → eligible H r s (l-j)
  ratio : cut.card * Q ≤ 15 * K * shifts.card

variable {H K Q r s : ℕ}

open Classical in
def shifts (H Q r s c : ℕ) : Finset ℕ :=
  (range (Q+1)).filter (fun j => ∃ a < min H r, c + a*s ≡ j [MOD r])

open Classical in
def cut (H K r s c : ℕ) : Finset ℕ :=
  (range (4*K+1)).filter (fun k => ∃ d ≤ 2*H, c + H*s + k ≡ d*s [MOD r])

private theorem residue_shift {r : ℕ} (hr : 1 ≤ r) (x y : ℕ) :
    (x + (r-1)*y) % r + y ≡ x [MOD r] := by
  refine ((Nat.mod_modEq _ _).add_right _).trans ?_
  rw [Nat.add_assoc, ← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hr]
  simp

private theorem many_translates (hr : 1 ≤ r) (hs : Nat.Coprime r s) (j H : ℕ) :
    min H r ≤ ((range r).filter (fun c => ∃ a < min H r, c + a*s ≡ j [MOD r])).card := by
  classical
  let g (a : ℕ) := (j+(r-1)*(a*s)) % r
  conv_lhs => rw [← card_range (min H r)]
  apply card_le_card_of_injOn g
  · intro a ha
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hr), a, mem_range.mp ha,
      residue_shift hr j (a*s)⟩
  · intro a ha b hb hab
    have t : g a + a*s ≡ g b + b*s [MOD r] :=
      (residue_shift hr j (a*s)).trans (residue_shift hr j (b*s)).symm
    rw [hab] at t
    have h : a*s ≡ b*s [MOD r] := (Nat.ModEq.refl (g b)).add_left_cancel t
    exact (h.cancel_right_of_coprime hs).eq_of_lt_of_lt
      ((mem_range.mp ha).trans_le (min_le_right _ _))
      ((mem_range.mp hb).trans_le (min_le_right _ _))

theorem choose_translate (hr : 1 ≤ r) (hs : Nat.Coprime r s) (H Q : ℕ) :
    ∃ c < r, min H r * (Q+1) ≤ r * (shifts H Q r s c).card := by
  classical
  have hav : min H r * (Q+1) ≤ ∑ c ∈ range r, (shifts H Q r s c).card := by
    simp only [shifts, card_filter]
    rw [sum_comm]
    calc
      _ = ∑ _ ∈ range (Q+1), min H r := by simp [Nat.mul_comm]
      _ ≤ _ := sum_le_sum fun j _ => by simpa only [card_filter] using many_translates hr hs j H
  obtain ⟨c, hc, hd⟩ := exists_max_image (range r) (fun c => (shifts H Q r s c).card)
    ⟨0, mem_range.mpr hr⟩
  refine ⟨c, mem_range.mp hc, hav.trans ?_⟩
  simpa using sum_le_sum hd

theorem cut_card (hr : 1 ≤ r) (hH : 1 ≤ H) (hrK : r ≤ K) (s c : ℕ) :
    r * (cut H K r s c).card ≤ 15 * K * min H r := by
  classical
  let D := (range (2*H+1)).image (fun d => (d*s) % r)
  have dcard : D.card ≤ 3 * min H r := by
    have h₁ : D.card ≤ 2*H+1 := by simpa using (card_image_le
      (s := range (2*H+1)) (f := fun d => d*s % r))
    have h₂ : D.card ≤ r := by
      suffices D ⊆ range r by simpa using card_le_card this
      intro x hx
      obtain ⟨d, _, rfl⟩ := mem_image.mp hx
      exact mem_range.mpr (Nat.mod_lt _ hr)
    omega
  have inj : (cut H K r s c).card ≤ ((range (4*K/r+1)) ×ˢ D).card := by
    apply card_le_card_of_injOn (fun k => (k / r, (c + H*s + k) % r))
    · intro k hk
      obtain ⟨hk', d, hd, h⟩ := mem_filter.mp hk
      have hk'' : k ≤ 4*K := Nat.lt_succ_iff.mp (mem_range.mp hk')
      exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hk'')),
        mem_image.mpr ⟨d, mem_range.mpr (Nat.lt_succ_of_le hd), h.symm⟩⟩
    · intro k _ l _ h
      have e : k / r = l / r := congrArg Prod.fst h
      have t : k ≡ l [MOD r] :=
        (Nat.ModEq.refl (c + H*s)).add_left_cancel (congrArg Prod.snd h)
      rw [← Nat.mod_add_div k r, show k % r = l % r from t, e, Nat.mod_add_div]
  rw [card_product, card_range] at inj
  have hq : r * (4*K/r + 1) ≤ 5*K := by
    rw [Nat.mul_add, Nat.mul_one]
    have := Nat.mul_div_le (4*K) r
    omega
  calc
    _ ≤ r * ((4*K/r+1) * D.card) := Nat.mul_le_mul_left _ inj
    _ = r * (4*K/r+1) * D.card := (Nat.mul_assoc _ _ _).symm
    _ ≤ 5*K * (3 * min H r) := Nat.mul_le_mul hq dcard
    _ = _ := by ring

theorem hit_cut {c j k : ℕ} (hj : j ∈ shifts H Q r s c)
    (hk : k + j ≤ 4*K) (hm : mult H r s (k+j) ≠ 0) :
    k ∈ cut H K r s c := by
  classical
  obtain ⟨_, a, ha, hj'⟩ := mem_filter.mp hj
  unfold mult at hm
  obtain ⟨⟨x,y⟩, hxy⟩ := card_ne_zero.mp hm
  obtain ⟨hxy', heq⟩ := mem_filter.mp hxy
  have hx : x ≤ H := (mem_Icc.mp (mem_product.mp hxy').1).2
  change x*s = y*r + (k+j) at heq
  refine mem_filter.mpr ⟨mem_range.mpr (by omega), x+H-a, by omega, ?_⟩
  have hx' : x*s ≡ k+j [MOD r] := by
    rw [heq]
    simp
  apply (Nat.ModEq.refl (a*s)).add_right_cancel
  rw [← Nat.add_mul, Nat.sub_add_cancel (show a ≤ x + H by omega), Nat.add_mul]
  calc
    _ = c+a*s + k + H*s := by ring
    _ ≡ j + k + H*s [MOD r] := (hj'.add_right _).add_right _
    _ ≡ x*s + H*s [MOD r] := by rw [Nat.add_comm j k]; exact hx'.symm.add_right _

theorem shift_gap {c j l : ℕ} (hj : j ∈ shifts H Q r s c)
    (hl : l ∈ shifts H Q r s c) (hjl : j ≤ l) : eligible H r s (l-j) := by
  classical
  obtain ⟨_, b, hb, hj'⟩ := mem_filter.mp hj
  obtain ⟨_, a, ha, hl'⟩ := mem_filter.mp hl
  refine ⟨a, by omega, b, by omega, (Nat.ModEq.refl c).add_left_cancel ?_⟩
  rw [← Nat.add_assoc]
  exact hl'.trans (by simpa [Nat.add_sub_of_le hjl] using (hj'.add_right (l-j)).symm)

theorem shiftData_exists (hH : 1 ≤ H) (hr : 1 ≤ r) (hrK : r ≤ K)
    (hs : Nat.Coprime r s) (Q : ℕ) : Nonempty (ShiftData H K Q r s) := by
  classical
  obtain ⟨c, _, hc⟩ := choose_translate hr hs H Q
  have hp : 0 < min H r * (Q+1) := Nat.mul_pos (by omega) (by omega)
  refine ⟨⟨shifts H Q r s c, cut H K r s c, (Nat.pos_of_mul_pos_left (hp.trans_le hc)),
    fun _ hj => Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp hj).1),
    filter_subset _ _, fun _ hj _ hk hm => hit_cut hj hk hm,
    fun _ hj _ hl hjl => shift_gap hj hl hjl, ?_⟩⟩
  apply Nat.le_of_mul_le_mul_left _ hr
  calc
    _ = r * (cut H K r s c).card * Q := (Nat.mul_assoc _ _ _).symm
    _ ≤ 15*K*min H r * (Q+1) := Nat.mul_le_mul (cut_card hr hH hrK s c) (by omega)
    _ ≤ 15*K*(r * (shifts H Q r s c).card) := by
      rw [Nat.mul_assoc (15*K)]
      exact Nat.mul_le_mul_left _ hc
    _ = _ := by ring

end RootSieve.Mask
