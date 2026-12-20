import SqrtBound.VDInput

/-! Stationary points and an interval with controlled endpoint costs. -/
noncomputable section
namespace RootSieve.VD

def phase (Y t : ℝ) : ℝ := Y/t
def grad (Y t : ℝ) : ℝ := -(Y/t^2)
def hess (Y t : ℝ) : ℝ := 2*Y/t^3
def third (Y t : ℝ) : ℝ := -(6*Y/t^4)
def fourth (Y t : ℝ) : ℝ := 24*Y/t^5
def point (Y r : ℝ) : ℝ := Real.sqrt (Y / (-r))
def amp (ψ : ℝ → ℝ) (M t : ℝ) : ℝ := ψ (t/M)
def comparison : ℝ := 40000000

structure Data (M F Y : ℝ) : Prop where
  m : 1 ≤ M
  f : 1 ≤ F
  lo : M * F / 8 ≤ Y
  hi : Y ≤ 32 * M * F

structure Span (M a b : ℝ) : Prop where
  a₀ : M/8 ≤ a
  a₁ : a ≤ M/4
  b₀ : 4*M ≤ b
  b₁ : b ≤ 8*M

variable {M F Y a b t r : ℝ}

lemma Data.mp (d : Data M F Y) : 0 < M := zero_lt_one.trans_le d.m
lemma Data.fp (d : Data M F Y) : 0 < F := zero_lt_one.trans_le d.f
lemma Data.yp (d : Data M F Y) : 0 < Y :=
  lt_of_lt_of_le (div_pos (mul_pos d.mp d.fp) (by norm_num)) d.lo

lemma Span.ap (s : Span M a b) (hm : 0 < M) : 0 < a := by linarith [s.a₀]
lemma Span.ab (s : Span M a b) (hm : 0 < M) : a < b := by linarith [s.a₁, s.b₀]
lemma Span.bp (s : Span M a b) (hm : 0 < M) : 0 < b := (s.ap hm).trans (s.ab hm)
lemma Span.width (s : Span M a b) (hm : 0 < M) :
    M ≤ comparison * (b-a) ∧ b-a ≤ comparison*M := by
  unfold comparison
  constructor <;> linarith [s.a₀,s.a₁,s.b₀,s.b₁]

lemma grad_neg (hy : 0 < Y) (ht : 0 < t) : grad Y t < 0 := by
  unfold grad
  exact neg_neg_of_pos (by positivity)

lemma grad_lt (hy : 0 < Y) (ha : 0 < a) (hab : a < b) : grad Y a < grad Y b := by
  have hb := ha.trans hab
  rw [grad, grad, neg_lt_neg_iff, div_lt_div_iff₀ (by positivity) (by positivity)]
  exact mul_lt_mul_of_pos_left ((sq_lt_sq₀ ha.le hb.le).mpr hab) hy

lemma point_pos (hy : 0 < Y) (hr : r < 0) : 0 < point Y r :=
  Real.sqrt_pos.mpr (div_pos hy (neg_pos.mpr hr))

lemma point_grad (hy : 0 < Y) (ht : 0 < t) : point Y (grad Y t) = t := by
  rw [point, grad, neg_neg, div_div_cancel₀ hy.ne', Real.sqrt_sq ht.le]

lemma grad_point (hy : 0 < Y) (hr : r < 0) : grad Y (point Y r) = r := by
  rw [grad, point, Real.sq_sqrt (div_nonneg hy.le (neg_nonneg.mpr hr.le)),
    div_div_cancel₀ hy.ne', neg_neg]

lemma inverse (hy : 0 < Y) (ha : 0 < a) (hb : 0 < b) :
    InverseOn a b (grad Y) (point Y) := by
  intro r hr
  have hr' := hr.2.trans_lt (grad_neg hy hb)
  have hx := point_pos hy hr'
  have he := grad_point hy hr'
  refine ⟨⟨?_,?_⟩, he, ?_⟩
  · by_contra! h
    exact (not_lt_of_ge hr.1) (he ▸ grad_lt hy hx h)
  · by_contra! h
    exact (not_lt_of_ge hr.2) (he ▸ grad_lt hy hb h)
  · intro t ht hit
    rw [← hit, point_grad hy (ha.trans_le ht.1)]

/-- Large slopes are rounded down to an integer. A small slope is replaced
by one quarter of itself so the nearest integer is exactly zero. -/
def snap (u : ℝ) := if u < 2 then u/4 else (⌊u⌋:ℝ)

lemma snap_bounds {u : ℝ} (hu : 0 < u) : u/4 ≤ snap u ∧ snap u ≤ u := by
  unfold snap
  split
  · constructor <;> linarith
  · constructor <;> linarith [Int.floor_le u, Int.lt_floor_add_one u]

lemma snap_pos {u : ℝ} (hu : 0 < u) : 0 < snap u :=
  lt_of_lt_of_le (by positivity) (snap_bounds hu).1

lemma edge_snap {u : ℝ} (hu : 0 < u) (M F : ℝ) : edge M F (-snap u) ≤ 4/u := by
  unfold snap
  split
  · rename_i h
    have hr : round (-(u/4)) = 0 := round_eq_zero_iff.mpr ⟨by linarith,by linarith⟩
    have hd : distZ (-(u/4)) = u/4 := by
      rw [distZ, hr, Int.cast_zero, sub_zero, abs_neg, abs_of_pos (by positivity)]
    simp only [edge, hd, (show u/4 ≠ 0 by positivity), ↓reduceIte]
    exact (min_le_right _ _).trans_eq (by field_simp)
  · have hd : distZ (-(⌊u⌋:ℝ)) = 0 := by
      rw [distZ, ← Int.cast_neg, round_intCast, sub_self, abs_zero]
    simp only [edge, hd, ↓reduceIte]
    positivity

def leftEnd (M Y : ℝ) : ℝ := point Y (-snap (64*(Y/M^2)))
def rightEnd (M Y : ℝ) : ℝ := point Y (-snap ((Y/M^2)/16))

lemma grad_left (hy : 0 < Y) (hm : 0 < M) :
    grad Y (leftEnd M Y) = -snap (64*(Y/M^2)) :=
  grad_point hy (neg_lt_zero.mpr (snap_pos (by positivity)))

lemma grad_right (hy : 0 < Y) (hm : 0 < M) :
    grad Y (rightEnd M Y) = -snap ((Y/M^2)/16) :=
  grad_point hy (neg_lt_zero.mpr (snap_pos (by positivity)))

lemma end_span (hy : 0 < Y) (hm : 0 < M) :
    Span M (leftEnd M Y) (rightEnd M Y) := by
  let u := 64*(Y/M^2)
  let v := (Y/M^2)/16
  have hu : 0 < u := by unfold u; positivity
  have hv : 0 < v := by unfold v; positivity
  have hsu := snap_pos hu
  have hsv := snap_pos hv
  unfold leftEnd rightEnd point
  rw [neg_neg, neg_neg]
  refine ⟨Real.le_sqrt_of_sq_le ?_, Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩,
    Real.le_sqrt_of_sq_le ?_, Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩⟩
  · rw [le_div_iff₀ hsu]
    exact (mul_le_mul_of_nonneg_left (snap_bounds hu).2 (by positivity)).trans_eq
      (by unfold u; field_simp; ring)
  · rw [div_le_iff₀ hsu]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (snap_bounds hu).1 (by positivity))
    unfold u
    field_simp
    norm_num
  · rw [le_div_iff₀ hsv]
    exact (mul_le_mul_of_nonneg_left (snap_bounds hv).2 (by positivity)).trans_eq
      (by unfold v; field_simp; ring)
  · rw [div_le_iff₀ hsv]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (snap_bounds hv).1 (by positivity))
    unfold v
    field_simp
    norm_num

end RootSieve.VD
