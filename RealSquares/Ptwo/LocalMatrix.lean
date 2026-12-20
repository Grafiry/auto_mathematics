import Ptwo.LocalMoments

/-! Quadratic forms in the signed Ramanujan basis. All reordering up to
this point is finite. The zero-frequency part is the totient norm. -/
noncomputable section
open Finset
open scoped BigOperators
namespace Ptwo.Local
open Trig

def entry (x : ℝ) (a d f : ℕ) : ℝ :=
  avg x a (fun b ↦ ram d b * ram f b) - if d = f then (d.totient:ℝ) else 0

lemma entry_symm (x : ℝ) (a d f : ℕ) : entry x a d f = entry x a f d := by
  unfold entry
  simp_rw [mul_comm (ram d _) (ram f _)]
  by_cases h : d = f
  · rw [h]
  · simp [h,Ne.symm h]

lemma sum_diag {d f : ℕ} (u : Parts d f) :
    (∑ r ∈ (Nat.gcd d f).divisors, sign r * mult (Nat.gcd d f) r *
      Trig.diag (den d f r)) = if d = f then (d.totient:ℝ) else 0 := by
  have h01 : ∀ r, den d f r = 1 → d = f ∧ r = 1 := by
    intro r he
    have h1 := Nat.eq_one_of_mul_eq_one_right he
    have h2 := Nat.eq_one_of_mul_eq_one_left he
    have hl := Nat.eq_one_of_mul_eq_one_right h1
    have hr := Nat.eq_one_of_mul_eq_one_left h1
    have ha := Parts.left_gcd (d:=d) (f:=f)
    have hb := Parts.right_gcd (d:=d) (f:=f)
    rw [hl,one_mul] at ha
    rw [hr,one_mul] at hb
    exact ⟨ha.symm.trans hb,h2⟩
  rw [sum_eq_single_of_mem 1 (Nat.one_mem_divisors.mpr u.sg.ne_zero)]
  · by_cases h : d = f
    · subst f
      have hd := Nat.pos_of_ne_zero u.sd.ne_zero
      simp [den,core,left,right,Nat.div_self hd,Trig.diag,sign,mult,choices,euler]
    · have hne : den d f 1 ≠ 1 := fun he ↦ h (h01 _ he).1
      simp [Trig.diag,h,hne]
  · intro r _ hne
    have h : den d f r ≠ 1 := fun he ↦ hne (h01 _ he).2
    simp [Trig.diag,h]

lemma avg_lin {ι : Type*} (x : ℝ) (a : ℕ) (G : Finset ι) (c : ι → ℝ)
    (v : ι → ℕ → ℝ) :
    avg x a (fun b ↦ ∑ i ∈ G, c i * v i b) =
      ∑ i ∈ G, c i * avg x a (v i) := by
  simp only [avg,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro m _
  ring

lemma entry_sum {d f : ℕ} (u : Parts d f) (x : ℝ) (a : ℕ) :
    entry x a d f =
      ∑ r ∈ (Nat.gcd d f).divisors, sign r * mult (Nat.gcd d f) r *
        (avg x a (ram (den d f r)) - Trig.diag (den d f r)) := by
  simp only [entry,u.ram_pair,mul_sub,sum_sub_distrib]
  rw [sum_diag u]
  congr 1
  exact avg_lin x a _ _ (fun r ↦ ram (den d f r))

lemma entry_bound {x R C : ℝ} (hx : 1 ≤ x) {a : ℕ} (ha : 0 < a)
    (hr : 0 < R) (hC : 0 ≤ C) (hc : Cubic (H x) a R C)
    {d f : ℕ} (u : Parts d f) (hd : (d:ℝ) ≤ R) (hf : (f:ℝ) ≤ R) :
    |entry x a d f| ≤ 2*C*zeta 3*((a:ℝ)/H x)^3 *
      ((d:ℝ)^2*d.totient*(f:ℝ)^3*row d f) := by
  have hh := H_pos hx
  have hz := zeta_nonneg 3
  rw [entry_sum u]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left u.moment_cube (by positivity :
    0 ≤ 2*C*zeta 3*((a:ℝ)/H x)^3))
  rw [mul_sum]
  apply sum_le_sum
  intro r hr'
  have hk : (den d f r:ℝ) ≤ R^2 := by
    refine (Nat.cast_le.mpr (u.den_le hr')).trans ?_
    rw [Nat.cast_mul,sq]
    exact mul_le_mul hd hf (by positivity) hr.le
  rw [abs_mul,abs_mul,abs_sign,one_mul,abs_of_nonneg (mult_nonneg _ _)]
  exact (mul_le_mul_of_nonneg_left (avg_ram_bound hx ha (u.sk hr') hr hk hc)
    (mult_nonneg _ _)).trans_eq (by ring)

lemma cost_form (x : ℝ) (a : ℕ) (S : Finset ℕ) (y : ℕ → ℝ) :
    (a:ℝ)*cost x a S y - sqNorm S y =
      ∑ d ∈ S, ∑ f ∈ S, y d * y f * entry x a d f := by
  have he : (a:ℝ)*cost x a S y =
      ∑ d ∈ S, ∑ f ∈ S, y d * y f * avg x a (fun b ↦ ram d b * ram f b) := by
    rw [cost,← mul_div_assoc,mul_div_right_comm,mul_sum]
    simp only [U,sq,sum_mul,mul_sum,avg]
    rw [sum_comm]
    apply sum_congr rfl
    intro d _
    rw [sum_comm]
    apply sum_congr rfl
    intro f _
    apply sum_congr rfl
    intro m _
    ring
  have hφ : sqNorm S y =
      ∑ d ∈ S, ∑ f ∈ S, y d*y f * (if d = f then (d.totient:ℝ) else 0) := by
    apply sum_congr rfl
    intro d hd
    rw [sum_eq_single_of_mem d hd]
    · simp; ring
    · intro f _ h
      simp [Ne.symm h]
  rw [he,hφ]
  simp only [entry,mul_sub,sum_sub_distrib]

lemma young {d f : ℕ} (hd : 0 < d) (hf : 0 < f) (u v w : ℝ) :
    2*(u*v*w) ≤
      u^2*((d:ℝ)/f)*|w| + v^2*((f:ℝ)/d)*|w| := by
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  have hf' : 0 < (f:ℝ) := by exact_mod_cast hf
  have h : 2*(|u| *|v|) ≤ u^2*((d:ℝ)/f) + v^2*((f:ℝ)/d) := by
    have hsq := sq_nonneg (|u| *(d:ℝ)-|v| *(f:ℝ))
    field_simp
    nlinarith [sq_abs u,sq_abs v,
      congrArg (fun t : ℝ ↦ t*(d:ℝ)^2) (sq_abs u),
      congrArg (fun t : ℝ ↦ t*(f:ℝ)^2) (sq_abs v)]
  refine (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  rw [abs_mul,abs_mul,← mul_assoc 2,← add_mul]
  exact mul_le_mul_of_nonneg_right h (abs_nonneg _)

lemma cost_rows {x : ℝ} {a : ℕ} {S : Finset ℕ} (hS : ∀ d ∈ S, 0 < d) (y : ℕ → ℝ) :
    (a:ℝ)*cost x a S y - sqNorm S y ≤
      ∑ d ∈ S, y d^2 * ∑ f ∈ S, ((d:ℝ)/f) * |entry x a d f| := by
  let G := fun (d f : ℕ) ↦ y d^2*((d:ℝ)/f)*|entry x a d f|
  have h : 2*((a:ℝ)*cost x a S y - sqNorm S y) ≤
      ∑ d ∈ S, ∑ f ∈ S, (G d f + G f d) := by
    rw [cost_form]
    simp only [mul_sum]
    apply sum_le_sum
    intro d hd
    apply sum_le_sum
    intro f hf
    unfold G
    rw [entry_symm x a f d]
    exact young (hS d hd) (hS f hf) _ _ _
  have h' : (∑ d ∈ S, ∑ f ∈ S, (G d f + G f d)) =
      2*(∑ d ∈ S, y d^2 * ∑ f ∈ S, ((d:ℝ)/f) * |entry x a d f|) := by
    simp only [sum_add_distrib]
    rw [sum_comm (f := fun d f ↦ G f d),← two_mul]
    simp only [G,mul_sum,mul_assoc]
  rw [h'] at h
  linarith

end Ptwo.Local
