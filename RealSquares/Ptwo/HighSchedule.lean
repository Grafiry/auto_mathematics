import Ptwo.HighPolicy

/-! Selection of one radius for the entire slab. -/
noncomputable section
open Real Finset
namespace Ptwo.High
open Fixed

def index (x : ℝ) (j : ℕ) := bucket (lower x j / L x)
def useBulk (m : Mesh) (n : ℕ) : Prop := m.first ≤ n ∧ n ≤ m.last

instance (m : Mesh) (n : ℕ) : Decidable (useBulk m n) := by unfold useBulk;infer_instance

def schedule (s : Scene) (m : Mesh) (x : ℝ) : Policy :=
  fun j ↦ if useBulk m (index x j)
    then some ((L x - lower x j + L x * value (gain s (index x j)))/2)
    else none

variable {s : Scene} {m : Mesh} {x Z : ℝ}

lemma index_lo (h : Applies s x Z) (j : ℕ) : value (index x j) ≤ lower x j / L x :=
  bucket_le (div_nonneg (le_trans (by have := h.lpos; positivity) (lower_ge _ _)) h.lpos.le)
lemma index_hi (x : ℝ) (j : ℕ) : lower x j / L x < value (index x j+1) := bucket_hi _

lemma mesh_parts (hm : validMesh s m = true) :
    0 < m.rows ∧ 0 < m.cuts ∧
    (m.last < m.first ∨
      1000 ≤ s.hi ∧ 100*s.h1 ≤ m.first ∧ m.last+1+36*s.h1 ≤ S ∧
      0 < lowerGain s m.first m.last ∧ 38*s.h1+(m.last+1) ≤ S+lowerGain s m.first m.last) := by
  simpa only [validMesh,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,and_assoc] using hm

lemma schedule_valid (h : Applies s x Z) (hm : validMesh s m = true) :
    Valid x (schedule s m x) := by
  intro j _ r hr
  unfold schedule at hr
  split at hr
  · rename_i huse
    obtain ⟨hfirst,hlast⟩ := huse
    obtain ⟨hs,hf,hb,hg,h38⟩ := (mesh_parts hm).2.2.resolve_left
      (not_lt.mpr (hfirst.trans hlast))
    have hl := h.lpos
    have h₀ := index_lo h j
    have h₁ := index_hi x j
    have h₂ := mono (Nat.add_le_add_right hlast 1)
    have h₃ := mono hb
    rw [value_add,value_natmul,value_S,Nat.cast_ofNat] at h₃
    have h₄ := mono h38
    rw [value_add,value_natmul,value_add S _,value_S,Nat.cast_ofNat] at h₄
    have h₅ := mono (hf.trans hfirst)
    rw [value_natmul,Nat.cast_ofNat] at h₅
    have hl1 : 1/L x ≤ value s.h1 := h.h_upper
    have hlow : 100 ≤ lower x j := by
      have ht : 100/L x ≤ lower x j/L x := by rw [show (100:ℝ)/L x = 100*(1/L x) by ring];linarith
      exact (div_le_div_iff_of_pos_right hl).mp ht
    have hbound : value (index x j+1) ≤ 1-36*value s.h1 := by linarith
    have hgain := (gain_bounds s hfirst hlast).1
    have he := schedule_le h hs hlow h₀ h₁.le hbound (hg.trans_le hgain)
    have hscaled : 1 ≤ value s.h1 * L x := (div_le_iff₀ hl).mp hl1
    have hu := (div_lt_iff₀ hl).mp h₁
    have hh := mul_le_mul_of_nonneg_right hbound hl.le
    have hv := mul_le_mul_of_nonneg_right (h₂.trans
      (show value (m.last+1) ≤ 1+value (gain s (index x j))-38*value s.h1 by
        linarith [mono hgain])) hl.le
    obtain rfl := Option.some.inj hr
    exact ⟨by unfold width;linarith only [hh,hscaled,hu],hlow,
      by linarith only [hv,hu,hscaled],by linarith only [he]⟩
  · contradiction

end Ptwo.High
