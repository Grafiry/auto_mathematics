import Ptwo.TrigMass
import Mathlib.NumberTheory.ArithmeticFunction.Misc

/-! Multiplication in the signed Ramanujan basis. The expansion is indexed
by the common primes which are retained in the resulting denominator. -/
noncomputable section
open Finset
open scoped BigOperators
namespace Ptwo.Local
open Trig

def euler (F : ℕ → ℝ) (n : ℕ) : ℝ := ∏ p ∈ n.primeFactors, F p

lemma euler_mul {d f : ℕ} (h : d.Coprime f) (F : ℕ → ℝ) :
    euler F (d*f) = euler F d * euler F f := by
  unfold euler
  rw [h.primeFactors_mul,prod_union h.disjoint_primeFactors]

lemma euler_id {d : ℕ} (hd : Squarefree d) : euler (fun p ↦ (p:ℝ)) d = d := by
  unfold euler
  rw [← Nat.cast_prod,Nat.prod_primeFactors_of_squarefree hd]

lemma euler_phi {d : ℕ} (hd : Squarefree d) :
    euler (fun p ↦ (p:ℝ)-1) d = d.totient := by
  refine sf_induction (P := fun k ↦ euler (fun p ↦ (p:ℝ)-1) k = k.totient) ?_ ?_ d hd
  · simp [euler]
  · intro p k hp hk hcp ih
    rw [euler_mul hcp, Nat.totient_mul hcp,Nat.cast_mul, phi_prime hp,ih]
    simp [euler,hp.primeFactors]

lemma convolution (F G : ℕ → ℝ) {d : ℕ} (hd : Squarefree d) :
    (∑ r ∈ d.divisors, euler F r * euler G (d/r)) = euler (fun p ↦ F p + G p) d := by
  let f := ArithmeticFunction.prodPrimeFactors F
  let g := ArithmeticFunction.prodPrimeFactors G
  have h : ArithmeticFunction.prodPrimeFactors (fun p ↦ (f+g) p) d = (f*g) d :=
    (ArithmeticFunction.IsMultiplicative.prodPrimeFactors F).prodPrimeFactors_add_of_squarefree
      (ArithmeticFunction.IsMultiplicative.prodPrimeFactors G) hd
  rw [ArithmeticFunction.prodPrimeFactors_apply hd.ne_zero,ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal (fun i j ↦ f i * g j)] at h
  refine Eq.trans ?_ (h.symm.trans ?_)
  · apply sum_congr rfl
    intro r hr
    have hr' := Nat.mem_divisors.mp hr
    have hr0 : r ≠ 0 := (Nat.pos_of_dvd_of_pos hr'.1 (Nat.pos_of_ne_zero hd.ne_zero)).ne'
    have hs0 : d/r ≠ 0 := Nat.div_ne_zero_iff.mpr ⟨hr0,Nat.divisor_le hr⟩
    unfold f g
    rw [ArithmeticFunction.prodPrimeFactors_apply hr0,ArithmeticFunction.prodPrimeFactors_apply hs0]
    rfl
  · apply prod_congr rfl
    intro p hp
    have hpr := (Nat.mem_primeFactors.mp hp).1
    unfold f g
    rw [ArithmeticFunction.add_apply,ArithmeticFunction.prodPrimeFactors_apply hpr.ne_zero,
      ArithmeticFunction.prodPrimeFactors_apply hpr.ne_zero,hpr.primeFactors]
    simp

/-- Product of the numbers p-2 over common primes retained in the dual
denominator. In particular the contribution with p=2 retained is zero. -/
def choices (r : ℕ) : ℝ := euler (fun p ↦ (p:ℝ)-2) r

def mult (g r : ℕ) : ℝ := choices r * (g/r).totient

lemma choices_nonneg (r : ℕ) : 0 ≤ choices r := by
  unfold choices euler
  apply prod_nonneg
  intro p hp
  exact sub_nonneg.mpr (by exact_mod_cast (Nat.mem_primeFactors.mp hp).1.two_le)

lemma mult_nonneg (g r : ℕ) : 0 ≤ mult g r :=
  mul_nonneg (choices_nonneg r) (Nat.cast_nonneg _)

lemma choices_le {r : ℕ} (hr : Squarefree r) : choices r ≤ r := by
  rw [← euler_id hr]
  unfold choices euler
  exact prod_le_prod (fun p hp ↦ sub_nonneg.mpr (by exact_mod_cast
    (Nat.mem_primeFactors.mp hp).1.two_le)) fun p _ ↦ by linarith

lemma mult_le {g r : ℕ} (hg : Squarefree g) (hr : r ∈ g.divisors) : mult g r ≤ g := by
  have hr' := (Nat.mem_divisors.mp hr).1
  calc
    mult g r ≤ (r:ℝ) * ((g/r:ℕ):ℝ) := mul_le_mul
      (choices_le (hg.squarefree_of_dvd hr')) (Nat.cast_le.mpr (Nat.totient_le _))
      (by positivity) (by positivity)
    _ = g := by rw [← Nat.cast_mul,Nat.mul_div_cancel' hr']

lemma ram_coprime {d f : ℕ} (h : d.Coprime f) (m : ℕ) :
    ram (d*f) m = ram d m * ram f m := euler_mul h _

lemma ram_sq {g : ℕ} (hg : Squarefree g) (m : ℕ) :
    ram g m ^ 2 = ∑ r ∈ g.divisors, sign r * mult g r * ram r m := by
  let F : ℕ → ℝ := fun p ↦ -1*((p:ℝ)-2)*(if p ∣ m then 1-(p:ℝ) else 1)
  let G : ℕ → ℝ := fun p ↦ (p:ℝ)-1
  calc
    _ = euler (fun p ↦ F p + G p) g := by
      rw [ram, ← prod_pow]
      apply prod_congr rfl
      intro p _
      unfold F G
      by_cases h : p ∣ m <;> simp only [h, ↓reduceIte] <;> ring
    _ = _ := by
      rw [← convolution F G hg]
      apply sum_congr rfl
      intro r hr
      have hs := hg.squarefree_of_dvd (Nat.div_dvd_of_dvd (Nat.mem_divisors.mp hr).1)
      rw [show euler G (g/r) = ((g/r).totient:ℝ) by exact euler_phi hs]
      simp only [F,sign,mult,choices,ram,euler,prod_mul_distrib]
      ring

def left (d f : ℕ) := d / Nat.gcd d f
def right (d f : ℕ) := f / Nat.gcd d f
def core (d f : ℕ) := left d f * right d f
def den (d f r : ℕ) := core d f * r

structure Parts (d f : ℕ) : Prop where
  sd : Squarefree d
  sf : Squarefree f

namespace Parts
variable {d f : ℕ} (u : Parts d f)

lemma left_gcd : left d f * Nat.gcd d f = d := Nat.div_mul_cancel (Nat.gcd_dvd_left d f)
lemma right_gcd : right d f * Nat.gcd d f = f := Nat.div_mul_cancel (Nat.gcd_dvd_right d f)
lemma core_gcd : core d f * Nat.gcd d f ^ 2 = d*f := by
  rw [core, sq, mul_mul_mul_comm, left_gcd, right_gcd]

include u

lemma sg : Squarefree (Nat.gcd d f) := u.sd.squarefree_of_dvd (Nat.gcd_dvd_left d f)
lemma sl : Squarefree (left d f) := u.sd.squarefree_of_dvd
  (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left d f))
lemma sr : Squarefree (right d f) := u.sf.squarefree_of_dvd
  (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right d f))
lemma cl : (left d f).Coprime (Nat.gcd d f) := by
  have hs : Squarefree (left d f * Nat.gcd d f) := by rw [left_gcd]; exact u.sd
  exact (Nat.squarefree_mul_iff.mp hs).1
lemma cr : (right d f).Coprime (Nat.gcd d f) := by
  have hs : Squarefree (right d f * Nat.gcd d f) := by rw [right_gcd]; exact u.sf
  exact (Nat.squarefree_mul_iff.mp hs).1
lemma clr : (left d f).Coprime (right d f) :=
  Nat.coprime_div_gcd_div_gcd (Nat.pos_of_ne_zero u.sg.ne_zero)
lemma sc : Squarefree (core d f) := (Nat.squarefree_mul u.clr).mpr ⟨u.sl,u.sr⟩
lemma cc : (core d f).Coprime (Nat.gcd d f) := u.cl.mul_left u.cr
lemma sc_r {r : ℕ} (hr : r ∈ (Nat.gcd d f).divisors) :
    (core d f).Coprime r := u.cc.of_dvd_right (Nat.mem_divisors.mp hr).1
lemma sk {r : ℕ} (hr : r ∈ (Nat.gcd d f).divisors) : Squarefree (den d f r) :=
  (Nat.squarefree_mul (u.sc_r hr)).mpr
    ⟨u.sc,u.sg.squarefree_of_dvd (Nat.mem_divisors.mp hr).1⟩

lemma den_le {r : ℕ} (hr : r ∈ (Nat.gcd d f).divisors) : den d f r ≤ d*f := by
  have hg := Nat.pos_of_ne_zero u.sg.ne_zero
  refine le_trans ?_ (core_gcd (d:=d) (f:=f)).le
  exact Nat.mul_le_mul_left _ ((Nat.divisor_le hr).trans (by nlinarith))

lemma ram_pair (m : ℕ) : ram d m * ram f m =
    ∑ r ∈ (Nat.gcd d f).divisors, sign r * mult (Nat.gcd d f) r * ram (den d f r) m := by
  have hd : ram d m = ram (left d f) m * ram (Nat.gcd d f) m := by
    rw [← ram_coprime u.cl,left_gcd]
  have hf : ram f m = ram (right d f) m * ram (Nat.gcd d f) m := by
    rw [← ram_coprime u.cr,right_gcd]
  rw [hd,hf,mul_mul_mul_comm,← ram_coprime u.clr,← sq,ram_sq u.sg,mul_sum]
  apply sum_congr rfl
  intro r hr
  rw [den,ram_coprime (u.sc_r hr),core]
  ring

end Parts

end Ptwo.Local
