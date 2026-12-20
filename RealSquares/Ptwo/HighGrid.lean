import Ptwo.HighPrice
import Ptwo.HighData

/-! Every normalized prime cell is covered by the grid. The recomputed
sum is a directed upper bound including both endpoint bins. -/
noncomputable section
open Finset Real
open scoped BigOperators
namespace Ptwo.High
open Fixed
variable {s : Scene} {m : Mesh} {x Z : ℝ}

def level (m : Mesh) (i : ℕ) := value (point m i)
def height (s : Scene) (m : Mesh) (i : ℕ) :=
  value (divU (fee s m (i/m.cuts) i) (point m i))

lemma positive_point (m : Mesh) (i : ℕ) : 0 < point m i :=
  lt_of_lt_of_le (by decide : 0 < start) (Nat.le_add_right _ _)

lemma point_mono (m : Mesh) : Monotone (point m) := by
  intro i j hij
  exact Nat.add_le_add_left (Nat.div_le_div_right (Nat.mul_le_mul_left _ hij)) _

lemma level_mono (m : Mesh) : Monotone (level m) := mono.comp (point_mono m)

lemma endpoints (hm : validMesh s m = true) :
    level m 0 = edgeLo ∧ level m (m.rows*m.cuts) = edgeHi := by
  obtain ⟨hr,hc,_⟩ := mesh_parts hm
  have h : 0 < m.rows*m.cuts := Nat.mul_pos hr hc
  constructor
  · norm_num [level,point,edgeLo,start,value,S]
  · rw [level,point,Nat.mul_div_cancel _ h]
    norm_num [start,finish,value,S,edgeHi]

private lemma cover_any (f : ℕ → ℝ) {t : ℝ} (n : ℕ) (h0 : f 0 ≤ t)
    (h₁ : t ≤ f (n+1)) : ∃ j ≤ n, f j ≤ t ∧ t ≤ f (j+1) := by
  induction n with
  | zero => exact ⟨0,le_rfl,h0,h₁⟩
  | succ n ih =>
    rcases le_total t (f (n+1)) with h|h
    · obtain ⟨j,hj,ht⟩ := ih h
      exact ⟨j,Nat.le_succ_of_le hj,ht⟩
    · exact ⟨n+1,le_rfl,h,h₁⟩

lemma grid_cover (hm : validMesh s m = true) {t : ℝ} (ht : t ∈ Set.Icc edgeLo edgeHi) :
    ∃ j ∈ range (m.rows*m.cuts), t ∈ Set.Icc (level m j) (level m (j+1)) := by
  obtain ⟨hr,hc,_⟩ := mesh_parts hm
  obtain ⟨h0,h1⟩ := endpoints hm
  generalize he : m.rows*m.cuts = n at h1 ⊢
  have hn : 0 < n := he ▸ Nat.mul_pos hr hc
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  obtain ⟨j,hj,hh⟩ := cover_any (level m) i (h0.trans_le ht.1) (ht.2.trans_eq h1.symm)
  exact ⟨j,mem_range.mpr (Nat.lt_succ_of_le hj),hh⟩

lemma grid_member (hm : validMesh s m = true) {j : ℕ} (hj : j ∈ range (m.rows*m.cuts)) :
    j/m.cuts < m.rows ∧ j/m.cuts*m.cuts ≤ j ∧ j+1 ≤ (j/m.cuts+1)*m.cuts := by
  have hc := (mesh_parts hm).2.1
  exact ⟨(Nat.div_lt_iff_lt_mul hc).mpr (mem_range.mp hj),Nat.div_mul_le_self _ _,
    by rw [Nat.add_mul,one_mul];exact Nat.lt_div_mul_add hc⟩

lemma grid_bound (hR : Full.RamareAkhilesh) (hrs : Rosser23) (hax : AxlerProduct)
    (h : Applies s x Z) (hm : validMesh s m = true)
    (hok : ∀ i < m.rows, rowOK s m i = true)
    {p : ℕ} (hp : p ∈ marks x) {t : ℝ} (ht : t ∈ cell x p)
    {j : ℕ} (hj : j ∈ range (m.rows*m.cuts))
    (h₀ : t ∈ Set.Icc (level m j) (level m (j+1))) :
    quote Z (offer x (schedule s m x) p) ≤ t * height s m j := by
  obtain ⟨h₁,h₂,h₃⟩ := grid_member hm hj
  have he := fee_bound hR hrs hax h hm hp ht (hok _ h₁)
    ⟨(level_mono m h₂).trans h₀.1,h₀.2.trans (level_mono m h₃)⟩ h₀
  have hp' := positive_point m j
  have hg : value (fee s m (j/m.cuts) j) ≤ height s m j * level m j :=
    (div_le_iff₀ (pos hp')).mp (le_divU _ hp')
  rw [mul_comm]
  exact he.trans (hg.trans (mul_le_mul_of_nonneg_left h₀.1 (nonneg _)))

private lemma sum_list (f : ℕ → ℕ) (n : ℕ) :
    ((List.range n).map f).sum = ∑ j ∈ range n, f j := by
  rw [← List.sum_toFinset f List.nodup_range]
  apply Finset.sum_congr _ (fun _ _ ↦ rfl)
  ext i
  simp

lemma total_eq (hm : validMesh s m = true) :
    total s m = ∑ j ∈ range (m.rows*m.cuts), amount s m (j/m.cuts) j := by
  have hc := (mesh_parts hm).2.1
  have h : ∀ k : ℕ, (∑ i ∈ range k, rowTotal s m i) =
      ∑ j ∈ range (k*m.cuts), amount s m (j/m.cuts) j := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ, Nat.succ_mul, sum_range_add, ih]
      refine congrArg (fun t : ℕ ↦ (∑ j ∈ range (k*m.cuts), amount s m (j/m.cuts) j) + t) ?_
      rw [rowTotal,sum_list]
      apply sum_congr rfl
      intro j hj
      have hj' := mem_range.mp hj
      have hd : (k*m.cuts+j)/m.cuts = k := by
        apply le_antisymm
        · rw [Nat.div_le_iff_le_mul hc]
          omega
        · rw [Nat.le_div_iff_mul_le hc]
          omega
      rw [hd]
  rw [total,sum_list]
  exact h m.rows

lemma area_bound (hm : validMesh s m = true) :
    (∑ j ∈ range (m.rows*m.cuts), (level m (j+1)-level m j) * height s m j) ≤
    value (total s m) := by
  rw [total_eq hm]
  have hval (A : Finset ℕ) (f : ℕ → ℕ) : value (∑ i ∈ A, f i) =
      ∑ i ∈ A, value (f i) := by rw [value,Nat.cast_sum,sum_div];rfl
  rw [hval]
  apply sum_le_sum
  intro j _
  rw [level,level,← value_sub (point_mono m (Nat.le_succ j))]
  exact le_mulU _ _

theorem result_of_check (hR : Full.RamareAkhilesh) (hrs : Rosser23) (hax : AxlerProduct)
    (hc : High.check s m = true) : Result s := by
  intro x Z h
  simp only [High.check,Bool.and_eq_true,List.all_eq_true,List.mem_range,decide_eq_true_eq] at hc
  obtain ⟨⟨hm,hok⟩,hcost⟩ := hc
  have hs := cells hrs hax h.hl
  have hpr : ∀ p ∈ marks x, ∀ t ∈ cell x p,
      ∃ j ∈ range (m.rows*m.cuts), t ∈ Set.Icc (level m j) (level m (j+1)) ∧
        quote Z (offer x (schedule s m x) p) ≤ t * height s m j := by
    intro p hp t ht
    have hset : t ∈ Set.Icc edgeLo edgeHi :=
      ⟨(hs.lo p hp).trans ht.1,ht.2.trans (hs.hi p hp)⟩
    obtain ⟨j,hj,h₀⟩ := grid_cover hm hset
    exact ⟨j,hj,h₀,grid_bound hR hrs hax h hm hok hp ht hj h₀⟩
  obtain ⟨A,y,hp,hb⟩ := panels hrs hax h.hx h.hl (schedule_valid h hm)
    (I:=range (m.rows*m.cuts)) (a:=level m) (b:=fun j ↦ level m (j+1)) (B:=height s m)
    (fun j _ ↦ level_mono m (Nat.le_succ j)) (fun _ _ ↦ nonneg _) hpr
  rw [← marks_eq h.hx]
  exact ⟨A,y,hp,hb.trans ((area_bound hm).trans ((mono hcost).trans_eq (micro_value _)))⟩

theorem result_of_accepted (hrs : Rosser23) (hax : AxlerProduct) (hR : Full.RamareAkhilesh)
    (ha : Accepted s) : Result s := by
  obtain ⟨m,h⟩ := ha
  exact result_of_check hR hrs hax h

end Ptwo.High
