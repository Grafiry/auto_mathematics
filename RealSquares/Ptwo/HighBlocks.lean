import Ptwo.HighDefs
import Ptwo.Gram

/-! Partition of the upper marked primes. A policy assigns a common
log-radius to some complete blocks, leaving all other primes local. -/
noncomputable section
open Real Finset
namespace Ptwo.High
variable {x Z u r : ℝ} {p j : ℕ}

lemma mem_marks : p ∈ marks x ↔ p.Prime ∧ 0.35*L x ≤ Real.log p ∧ Real.log p < L x := by
  rw [marks,mem_slab]
  exact and_congr_right fun hp ↦
    ⟨fun h ↦ ⟨(Real.le_log_iff_exp_le (zero_lt_one.trans (prime_gt hp))).mpr h.1,
      (Real.log_lt_iff_lt_exp (zero_lt_one.trans (prime_gt hp))).mpr h.2⟩,
    fun h ↦ ⟨(Real.le_log_iff_exp_le (zero_lt_one.trans (prime_gt hp))).mp h.1,
      (Real.log_lt_iff_lt_exp (zero_lt_one.trans (prime_gt hp))).mp h.2⟩⟩

lemma marks_eq (hx : 1 ≤ x) :
    marks x = below (x+1) \ below (Real.exp (0.35*L x)) := by
  rw [marks,slab,show Real.exp (L x) = x+1 from Real.exp_log (by linarith : 0 < x+1)]

lemma lower_ge (x : ℝ) (j : ℕ) : 0.35*L x ≤ lower x j :=
  le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) width_pos.le)

lemma slot_iff (hp : p ∈ marks x) :
    slot x p = j ↔ lower x j ≤ Real.log p ∧ Real.log p < lower x j + width := by
  have h := (mem_marks.mp hp).2.1
  have h0 := div_nonneg (sub_nonneg.mpr h) width_pos.le
  unfold slot lower
  rw [Nat.floor_eq_iff h0,le_div_iff₀ width_pos,div_lt_iff₀ width_pos]
  constructor <;> intro h <;> constructor <;> linarith [h.1,h.2]

lemma slot_bounds (hp : p ∈ marks x) :
    lower x (slot x p) ≤ Real.log p ∧ Real.log p < lower x (slot x p)+width :=
  (slot_iff hp).mp rfl

lemma mem_chunk (hp : p ∈ chunk x j) :
    p ∈ marks x ∧ lower x j ≤ Real.log p ∧ Real.log p < lower x j+width := by
  obtain ⟨hm,he⟩ := mem_filter.mp hp
  exact ⟨hm,(slot_iff hm).mp he⟩

lemma chunk_eq (h : lower x j + width ≤ L x) :
    chunk x j = group (lower x j) := by
  ext p
  rw [mem_group]
  constructor
  · intro hp
    obtain ⟨hm,hl,hu⟩ := mem_chunk hp
    have hp' := (mem_marks.mp hm).1
    have hp0 := zero_lt_one.trans (prime_gt hp')
    exact ⟨hp',(Real.le_log_iff_exp_le hp0).mp hl,(Real.log_lt_iff_lt_exp hp0).mp hu⟩
  · rintro ⟨hp,hl,hu⟩
    have hp0 := zero_lt_one.trans (prime_gt hp)
    have h₁ := (Real.le_log_iff_exp_le hp0).mpr hl
    have h₂ := (Real.log_lt_iff_lt_exp hp0).mpr hu
    have hmem : p ∈ marks x :=
      mem_marks.mpr ⟨hp,(lower_ge _ _).trans h₁,h₂.trans_le h⟩
    exact mem_filter.mpr ⟨hmem,(slot_iff hmem).mpr ⟨h₁,h₂⟩⟩

lemma partition (x : ℝ) (f : ℕ → ℝ) :
    ∑ j ∈ slots x, ∑ p ∈ chunk x j, f p = ∑ p ∈ marks x, f p :=
  sum_fiberwise_of_maps_to (g:=slot x) (fun _ hp ↦ mem_image_of_mem _ hp) f

structure Eligible (l u r : ℝ) : Prop where
  full : u+width ≤ l
  loglower : 100 ≤ u
  radius : 19 ≤ r
  scale : 2*r ≤ l-u+slack l u

lemma Eligible.early {l : ℝ} (hu : 0.35*l ≤ u) (he : Eligible l u r) :
    r < u ∧ r < l/2 := by
  have h := he.scale
  have h₁ : slack l u ≤ (u-l/2-18.52-Real.log u)/2 := min_le_left _ _
  have hu' := he.loglower
  have hl := Real.log_nonneg (show 1 ≤ u by linarith)
  constructor <;> linarith [he.full,width_pos]

lemma local_early {l t : ℝ} (hl : 21.75 ≤ l) (ht : 0.35*l ≤ t) :
    localRadius l t < t ∧ localRadius l t < l/2 := by
  unfold localRadius
  constructor <;> linarith

lemma local_scale (hx : 1 ≤ x) (hl : 21.75 ≤ L x) (hp : p.Prime) :
    Real.exp (localRadius (L x) (Real.log p)) ^ 2 ≤ 2*H x/p := by
  have hh := Trig.H_pos hx
  have hp0 := zero_lt_one.trans (prime_gt hp)
  rw [← Real.exp_nat_mul,← Real.le_log_iff_exp_le (by positivity),
    Real.log_div (by positivity) hp0.ne',Real.log_mul (by norm_num) hh.ne',Nat.cast_ofNat]
  unfold localRadius
  linarith [(logH hx hl).1,Real.log_two_gt_d9]

structure Offer where
  r : ℝ
  gap : ℝ
  k : ℝ
  c : ℝ

def single (l t : ℝ) : Offer :=
  let r := localRadius l t
  ⟨r,l-t,3,rowConst (Real.exp r)⟩

def shared (l u r : ℝ) : Offer := ⟨r,l-u,1/2,0.2⟩

abbrev Policy := ℕ → Option ℝ

def Valid (x : ℝ) (π₀ : Policy) : Prop :=
  ∀ j ∈ slots x, ∀ r, π₀ j = some r → Eligible (L x) (lower x j) r

def offer (x : ℝ) (π₀ : Policy) (p : ℕ) : Offer :=
  match π₀ (slot x p) with
  | none => single (L x) (Real.log p)
  | some r => shared (L x) (lower x (slot x p)) r

lemma row_nonneg (r : ℝ) : 0 ≤ rowConst (Real.exp r) := by
  unfold rowConst
  split_ifs <;> norm_num

structure Fits (x : ℝ) (p : ℕ) (o : Offer) : Prop where
  nonneg : 0 ≤ o.r
  c : 0 ≤ o.c
  early : o.r < Real.log p
  half : o.r < L x/2
  gap : L x-Real.log p ≤ o.gap

theorem fits (hl : 21.75 ≤ L x) {π₀ : Policy} (hπ : Valid x π₀)
    (hp : p ∈ marks x) : Fits x p (offer x π₀ p) := by
  obtain ⟨_,ht,ht'⟩ := mem_marks.mp hp
  unfold offer
  split
  · obtain ⟨he,hf⟩ := local_early hl ht
    exact ⟨by simp only [single,localRadius];linarith,row_nonneg _,he,hf,le_rfl⟩
  · rename_i r hr
    have hs := hπ (slot x p) (mem_image_of_mem _ hp) r hr
    obtain ⟨he,hf⟩ := Eligible.early (lower_ge x (slot x p)) hs
    have hlo := (slot_bounds hp).1
    exact ⟨le_trans (by norm_num) hs.radius,by norm_num [shared],
      he.trans_le hlo,hf,sub_le_sub_left hlo _⟩

end Ptwo.High
