import Ptwo.EarlyBands
import Ptwo.SmallWideWeights
import Ptwo.Gram

/-! A single minimizing coefficient vector for each marked prime,
independent of which quadrature rectangle meets its quantile cell. -/
noncomputable section
open Finset Real
namespace Ptwo.Early
open Gram Pack Fixed Calc

def rad (v : Run) (x : ℝ) (p : ℕ) := value v.scale * L x - T p/2
def scaleZ (v : Run) (x : ℝ) (p : ℕ) := rad v x p / T p
def RR (v : Run) (x : ℝ) (p : ℕ) := exp (lam * rad v x p)
def head (x : ℝ) (p : ℕ) := Real.sqrt (L x - Real.log p)
def active (S' : Finset ℕ) (Z : ℝ) (p : ℕ) :=
  (below p).filter fun (q : ℕ) => Z ≤ (q:ℝ) ∧ ∃ d ∈ S', q ∣ d

structure Mark (v : Run) (x Z : ℝ) (p : ℕ) (ρ : ℝ → ℝ)
    (S' : Finset ℕ) (g : ℕ → ℝ) : Prop where
  valid : Valid v x Z
  member : p ∈ Repeat.marks x Z
  rad3 : 3 ≤ lam*rad v x p
  positive : 0 < rad v x p
  limit : RR v x p < exp (L x/2)
  legal : (RR v x p)^2 ≤ 3.33*H x/p
  measure : CellMass.RefinedEnclosure (cumulative ρ) p (rad v x p) 3 beta (RR v x p) S' g

variable {v : Run} {x Z : ℝ} {p q : ℕ} {ρ : ℝ → ℝ}
  {S' : Finset ℕ} {g : ℕ → ℝ}

theorem mark_exists (h : Valid v x Z) (hr : Rosser23) (ha : AxlerProduct) (hd : Dickman ρ)
    (hp : p ∈ Repeat.marks x Z) : ∃ A f, Mark v x Z p ρ A f := by
  have h₁ := Repeat.mem_marks.mp hp
  have hℓ := h.hlpos
  have hm : T p / L x ≤ 0.36 :=
    (span hℓ h₁.1).le.trans ((h.prime_top hp hr ha).trans h.ep)
  have hh := (div_le_iff₀ hℓ).mp hm
  have ht : 3 ≤ lam*rad v x p := by
    have hw := mul_le_mul_of_nonneg_right h.k hℓ.le
    unfold lam rad
    linarith only [hw,hh,h.hl]
  have hpos : 0 < rad v x p :=
    pos_of_mul_pos_right (by linarith only [ht] : 0 < lam * rad v x p) CellMass.lam_pos.le
  have hR : exp 3 ≤ RR v x p := exp_le_exp.mpr ht
  have hR₁ : 1 ≤ RR v x p := (one_le_exp (by norm_num : (0:ℝ) ≤ 3)).trans hR
  have he : 2 * log (RR v x p) ≤ L x - lam * T p + 1.2 := by
    rw [RR,log_exp,rad]
    linarith only [h.kmax]
  have hp4 : 4 ≤ (p:ℝ) := by
    have hw := h.pmin
    exact le_trans (by exact_mod_cast (show 4 ≤ v.pmin by omega)) (h.p_lower hp)
  have hlog : 1.2 < log p := by
    have h₂ := Real.log_le_log (by norm_num : (0:ℝ) < 4) hp4
    rw [Real.log_four_eq] at h₂
    linarith only [h₂,Real.log_two_gt_d9]
  have hl : RR v x p < exp (L x/2) := by
    apply (log_lt_iff_lt_exp (zero_lt_one.trans_le hR₁)).mp
    linarith only [he,hlog,Product.log_le hr ha (show 2 < (p:ℝ) by linarith only [hp4])]
  have hE := Boost.scale_ineq hr ha h.hx h.hl h₁.1 (h.p3 hp) (zero_lt_one.trans_le hR₁) he
  obtain ⟨S₁,g₁,hm₁⟩ := CellMass.measure_refined hd.profile hr ha
    (show 3 ≤ (p:ℝ) by linarith only [hp4]) hpos (by norm_num : (0:ℝ) ≤ 3)
    beta_pos le_rfl hR₁ (by rw [RR,log_exp,add_zero]) (Boost.bound hd)
  exact ⟨S₁,g₁,h,hp,ht,hpos,hl,hE,hm₁⟩

namespace Mark
variable (M : Mark v x Z p ρ S' g)
include M

lemma zpos : 0 < scaleZ v x p := div_pos M.positive (T_pos p)

lemma z_eq : scaleZ v x p = value v.scale / l (L x) p - 1/2 := by
  have := T_pos p
  have := M.valid.hlpos
  rw [scaleZ,rad,l]
  field_simp

lemma prime : p.Prime := (Repeat.mem_marks.mp M.member).1

lemma head_sq : head x p ^ 2 = L x - log p := by
  apply sq_sqrt
  have ht : log p < 0.35*L x := (log_lt_iff_lt_exp
    (by exact_mod_cast M.prime.pos : (0:ℝ)<p)).mpr (Repeat.mem_marks.mp M.member).2.2
  linarith only [ht,M.valid.hlpos]

lemma data : Gram.Data S' (active S' Z p) g :=
  ⟨M.measure.one,M.measure.pos,fun _ hq => (mem_below.mp (mem_filter.mp hq).1).2⟩

lemma active_iff : q ∈ active S' Z p ↔
    q.Prime ∧ Z ≤ (q:ℝ) ∧ (∃ d ∈ S', q ∣ d) := by
  rw [active,mem_filter,mem_below]
  constructor
  · exact fun h => ⟨h.1.2,h.2⟩
  · intro h
    obtain ⟨d,hd,hq⟩ := h.2.2
    have hv := Nat.mem_primeFactors.mpr ⟨h.1,hq,(M.measure.sf d hd).ne_zero⟩
    exact ⟨⟨M.measure.support _ hd _ hv,h.1⟩,h.2⟩

omit M in
lemma earlier (hq : q ∈ active S' Z p) : (q:ℝ) < p := (mem_below.mp (mem_filter.mp hq).1).1
lemma q3 (hq : q ∈ active S' Z p) : 3 ≤ q := by
  exact_mod_cast (M.valid.zp.trans_le (M.active_iff.mp hq).2.1)

lemma usable {y : ℕ → ℝ} (hy : Feasible S' (active S' Z p) (head x p) y) :
    High.Permit x Z p S' y := by
  refine ⟨fun d hd => ⟨M.measure.sf _ hd,(M.measure.size _ hd).trans_lt M.limit,
    fun q hq => Nat.cast_lt.mp (M.measure.support _ hd _ hq)⟩,?_,?_,?_⟩
  · rw [hy.1]; exact sqrt_nonneg _
  · rw [hy.1,M.head_sq]
  · intro q hq hz hv
    rw [hy.1]
    exact hy.2 _ (M.active_iff.mpr ⟨hq,hz,hv⟩)

lemma bill_le (y : ℕ → ℝ) : cost x p S' y ≤ obj S' g y / p := by
  have hR : exp 3 ≤ RR v x p := exp_le_exp.mpr M.rad3
  exact (Boost.local_bound M.valid.hx M.prime.pos hR M.legal
    (fun d hd => ⟨M.measure.sf _ hd,M.measure.size d hd⟩) y).trans
    (div_le_div_of_nonneg_right (SmallWide.norm_le M.measure.toEnclosure (exp_pos _) y)
      (Nat.cast_nonneg _))

end Mark
end Ptwo.Early
