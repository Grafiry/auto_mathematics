import Ptwo.HighBlocks
import Ptwo.Local

/-! Choose the true minimizer once per distinct offer. Pointwise price
certificates can then be reused on every covering cell, even when they
arise from different feasible vectors. -/
noncomputable section
open Real Finset
open scoped BigOperators
namespace Ptwo.High

def objective (o : Offer) (w : ℕ → ℝ) :=
  Gram.obj (Full.support o.r) (Full.weight o.k o.c o.r) w

def feasible (Z : ℝ) (o : Offer) (w : ℕ → ℝ) :=
  Gram.Feasible (Full.support o.r) (qualified Z o.r) (Real.sqrt o.gap) w

def best (Z : ℝ) (o : Offer) : ℕ → ℝ :=
  Classical.epsilon (fun w ↦ feasible Z o w ∧
    ∀ z : ℕ → ℝ, feasible Z o z → objective o w ≤ objective o z)

def quote (Z : ℝ) (o : Offer) := objective o (best Z o)

variable {x Z u r : ℝ} {p j : ℕ} {o : Offer} {π₀ : Policy}

lemma minimizer (Z : ℝ) (hr : 0 ≤ o.r) (hc : 0 ≤ o.c) :
    feasible Z o (best Z o) ∧ ∀ z : ℕ → ℝ, feasible Z o z → quote Z o ≤ objective o z := by
  have hQ : ∀ q ∈ qualified Z o.r, q.Prime := fun _ h ↦ (mem_filter.mp h).2.1
  have hd := Full.gram_data o.k hc hr hQ
  obtain ⟨w,_,hf,_,_,hmin,_⟩ := Gram.exact_duality hd (Real.sqrt_nonneg o.gap)
  exact Classical.epsilon_spec (p:=fun w ↦ feasible Z o w ∧
    ∀ z : ℕ → ℝ, feasible Z o z → objective o w ≤ objective o z) ⟨w,hf,hmin⟩

lemma quote_bound {B : ℝ} (hr : 0 ≤ o.r) (hc : 0 ≤ o.c)
    (hp : Priced Z o.r o.gap o.k o.c B) : quote Z o ≤ B := by
  obtain ⟨z,hz,hb⟩ := hp
  exact ((minimizer Z hr hc).2 z hz).trans hb

lemma permitted (Z : ℝ) (hp : p ∈ marks x) (h : Fits x p o) :
    Permit x Z p (Full.support o.r) (best Z o) := by
  obtain ⟨hbase,hfirst⟩ := (minimizer Z h.nonneg h.c).1
  have hp' := (mem_marks.mp hp).1
  have h₀ : 0 < o.gap := (sub_pos.mpr (mem_marks.mp hp).2.2).trans_le h.gap
  refine ⟨?_,by rw [hbase];positivity,by rw [hbase,Real.sq_sqrt h₀.le];exact h.gap,?_⟩
  · intro d hd
    obtain ⟨hs,hdr⟩ := Full.mem_support.mp hd
    refine ⟨hs,hdr.trans_lt (Real.exp_lt_exp.mpr h.half),?_⟩
    intro q hq
    have hqd := Nat.le_of_dvd (Full.support_pos hd) (Nat.mem_primeFactors.mp hq).2.1
    have he := (Real.lt_log_iff_exp_lt (zero_lt_one.trans (prime_gt hp'))).mp h.early
    exact_mod_cast (Nat.cast_le.mpr hqd).trans_lt (hdr.trans_lt he)
  · intro q hq hz hex
    obtain ⟨d,hd,hdiv⟩ := hex
    have hqd := Nat.le_of_dvd (Full.support_pos hd) hdiv
    have hq' := Full.mem_support.mpr ⟨hq.squarefree,
      (Nat.cast_le.mpr hqd).trans (Full.mem_support.mp hd).2⟩
    rw [hbase]
    exact hfirst q (mem_filter.mpr ⟨hq',hq,hz⟩)

def bill (x Z : ℝ) (π₀ : Policy) (p : ℕ) := quote Z (offer x π₀ p) / p
def actual (x Z : ℝ) (π₀ : Policy) (p : ℕ) :=
  cost x p (Full.support (offer x π₀ p).r) (best Z (offer x π₀ p))

private lemma local_charge (Z : ℝ) (hx : 1 ≤ x) (hl : 21.75 ≤ L x) (hp : p ∈ marks x)
    (hn : π₀ (slot x p) = none) : actual x Z π₀ p ≤ bill x Z π₀ p := by
  let o := single (L x) (Real.log p)
  have he : offer x π₀ p = o := by rw [offer,hn]
  have hpr := (mem_marks.mp hp).1
  have hr : 0 ≤ o.r := by
    simp only [o,single,localRadius]
    linarith [(mem_marks.mp hp).2.2]
  have hq : quote Z o = localNorm (Real.exp o.r) (rowConst (Real.exp o.r))
      (Full.support o.r) (best Z o) := Full.obj_cubic _ _ _
  rw [actual,bill,he,hq]
  exact localBound x p (Real.exp o.r) (Full.support o.r) (best Z o) hx hpr.pos
    (Real.one_le_exp hr) (local_scale hx hl hpr) (fun _ hd ↦ Full.mem_support.mp hd)

private lemma chunk_charge (hax : AxlerProduct) (hx : 1 ≤ x) (hl : 21.75 ≤ L x)
    (hπ : Valid x π₀) (Z : ℝ) (hj : j ∈ slots x) :
    (∑ p ∈ chunk x j, actual x Z π₀ p) ≤ ∑ p ∈ chunk x j, bill x Z π₀ p := by
  cases he : π₀ j with
  | none =>
    apply sum_le_sum
    intro p hp
    obtain ⟨hp,hj⟩ := mem_filter.mp hp
    exact local_charge Z hx hl hp (by rw [hj,he])
  | some r =>
    let o := shared (L x) (lower x j) r
    have h := hπ _ hj _ he
    have ho : ∀ p ∈ chunk x j, offer x π₀ p = o := by
      intro p hp
      rw [offer,(mem_filter.mp hp).2,he]
    have hcost := slab_cost hax hx hl h.loglower (le_trans (by norm_num) h.radius) h.scale
      (best Z o)
    have hq : quote Z o = Full.halfNorm (Real.exp r) 0.2 (Full.support r) (best Z o) :=
      Full.obj_half _ _ _
    rw [← hq,mass,← chunk_eq h.full,mul_sum] at hcost
    calc
      _ = ∑ p ∈ chunk x j, cost x p (Full.support r) (best Z o) := by
        apply sum_congr rfl
        intro p hp
        rw [actual,ho p hp];rfl
      _ ≤ _ := hcost.trans_eq (sum_congr rfl fun p hp ↦ by
        rw [bill,ho p hp,mul_one_div])

theorem assemble (hax : AxlerProduct) (hx : 1 ≤ x) (hl : 21.75 ≤ L x)
    (hπ : Valid x π₀) (Z : ℝ) :
    ∃ (S : ℕ → Finset ℕ) (y : ℕ → ℕ → ℝ), Strategy x Z S y ∧
      (∑ p ∈ marks x, cost x p (S p) (y p)) ≤ ∑ p ∈ marks x, bill x Z π₀ p := by
  refine ⟨fun p ↦ Full.support (offer x π₀ p).r,fun p ↦ best Z (offer x π₀ p),
    fun p hp ↦ permitted Z hp (fits hl hπ hp),?_⟩
  change (∑ p ∈ marks x, actual x Z π₀ p) ≤ _
  rw [← partition,← partition x (bill x Z π₀)]
  exact sum_le_sum fun _ hj ↦ chunk_charge hax hx hl hπ Z hj

end Ptwo.High
