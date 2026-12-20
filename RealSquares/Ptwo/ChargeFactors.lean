import Ptwo.ChargeDefs

/-! The first three prime factors, with repetitions retained. -/

noncomputable section
open Finset
namespace Ptwo.Charge

variable {m a b c : ℕ} {x ell : ℝ}

structure First (m a b c : ℕ) : Prop where
  pa : a.Prime
  pb : b.Prime
  pc : c.Prime
  ab : a ≤ b
  bc : b ≤ c
  abc : a*b*c ∣ m
  least : ∀ q : ℕ, q.Prime → q ∣ m → a ≤ q
  second : ∀ q : ℕ, q.Prime → q ∣ m → q < b → q = a

private theorem first_three {l : List ℕ} (h : 3 ≤ l.length) :
    ∃ a b c t, l = a :: b :: c :: t := by
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c,t⟩⟩⟩
  · simp at h
  · simp at h
  · simp at h
  · exact ⟨a,b,c,t,rfl⟩

theorem first_exists (hm : 1 ≤ m) (hΩ : 3 ≤ Omega m) : ∃ a b c, First m a b c := by
  obtain ⟨a,b,c,t,hf⟩ := first_three (l:=m.primeFactorsList) hΩ
  have hs := (Nat.primeFactorsList_sorted m).pairwise
  rw [hf, List.pairwise_cons, List.pairwise_cons] at hs
  have h₁ := hs.1
  have h₂ := hs.2.1
  have hp : ∀ q ∈ a :: b :: c :: t, Nat.Prime q :=
    fun q hq => Nat.prime_of_mem_primeFactorsList (hf.symm ▸ hq)
  have hq : ∀ q : ℕ, q.Prime → q ∣ m → q ∈ a :: b :: c :: t :=
    fun q h d => hf ▸ (Nat.mem_primeFactorsList (Nat.ne_of_gt hm)).mpr ⟨h,d⟩
  refine ⟨a,b,c, hp a (by simp), hp b (by simp), hp c (by simp),
    h₁ b (by simp), h₂ c (by simp), ?_, ?_, ?_⟩
  · have hl := Nat.prod_primeFactorsList (Nat.ne_of_gt hm)
    simp only [hf, List.prod_cons] at hl
    exact ⟨t.prod, hl.symm.trans (by ring)⟩
  · intro q h d
    rcases List.mem_cons.mp (hq q h d) with e|he
    · exact e.ge
    · exact h₁ q he
  · intro q h d hlt
    rcases List.mem_cons.mp (hq q h d) with e|he
    · exact e
    rcases List.mem_cons.mp he with e|he
    · exact (hlt.ne e).elim
    · exact (not_le.mpr hlt (h₂ q he)).elim

theorem band_upper (hx : 1 ≤ x) (hL : L x ≤ ell) (hm : m ∈ band x) :
    (m:ℝ) < Real.exp (2*ell) := by
  have hx' : 0 < x+1 := by linarith
  have h : x+1 ≤ Real.exp ell := (Real.exp_log hx').symm.trans_le (Real.exp_le_exp.mpr hL)
  rw [two_mul, Real.exp_add, ← sq]
  exact (mem_filter.mp hm).2.2.trans_le (pow_le_pow_left₀ hx'.le h 2)

theorem log_nonneg {p : ℕ} (hp : p.Prime) : 0 ≤ Real.log p :=
  Real.log_nonneg (by exact_mod_cast hp.pos)

theorem log_mono {p q : ℕ} (hp : p.Prime) (h : p ≤ q) : Real.log p ≤ Real.log q :=
  Real.log_le_log (by exact_mod_cast hp.pos) (Nat.cast_le.mpr h)

theorem lt_exp {p : ℕ} (hp : p.Prime) (h : Real.log p < ell) : (p:ℝ) < Real.exp ell :=
  (Real.log_lt_iff_lt_exp (by exact_mod_cast hp.pos : 0 < (p:ℝ))).mp h

namespace First
variable (f : First m a b c)
include f

theorem dvd₁ : a ∣ m := dvd_trans (dvd_mul_of_dvd_left (dvd_mul_right a b) c) f.abc
theorem dvd₂ : b ∣ m := dvd_trans (dvd_mul_of_dvd_left (dvd_mul_left b a) c) f.abc
theorem dvd₃ : c ∣ m := dvd_trans (dvd_mul_left c (a*b)) f.abc

theorem sq₁ (he : a = b) : a^2 ∣ m := by
  rw [sq, show a*a = a*b by rw [he]]
  exact dvd_trans (dvd_mul_right (a*b) c) f.abc

theorem sq₂ (he : b = c) : b^2 ∣ m := by
  refine dvd_trans ?_ f.abc
  exact ⟨a, by rw [he]; ring⟩

theorem log_sum (hm : 1 ≤ m) (hu : (m:ℝ) < Real.exp (2*ell)) :
    Real.log a + Real.log b + Real.log c < 2*ell := by
  have ha : 0 < (a:ℝ) := by exact_mod_cast f.pa.pos
  have hb : 0 < (b:ℝ) := by exact_mod_cast f.pb.pos
  have hc : 0 < (c:ℝ) := by exact_mod_cast f.pc.pos
  rw [← Real.log_mul ha.ne' hb.ne', ← Real.log_mul (by positivity) hc.ne',
    Real.log_lt_iff_lt_exp (by positivity)]
  exact lt_of_le_of_lt (by exact_mod_cast Nat.le_of_dvd hm f.abc) hu

end First
end Ptwo.Charge
