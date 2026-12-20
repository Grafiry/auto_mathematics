import Ptwo.BilEuler
import Ptwo.BilDefs
import Ptwo.LocalMatrix

/-! Exact expansion of a square by the reduced denominator. All coefficients
with that denominator are added with their original signs. -/
noncomputable section
open Finset
open scoped BigOperators ComplexConjugate
namespace Ptwo.Bil
open Trig Local

abbrev Trip := Σ _t : ℕ × ℕ, ℕ

def triples (S : Finset ℕ) : Finset Trip :=
  (S ×ˢ S).sigma (fun u ↦ (Nat.gcd u.1 u.2).divisors)

def key (i : Trip) := den i.1.1 i.1.2 i.2
def wt (i : Trip) := mult (Nat.gcd i.1.1 i.1.2) i.2
def val (y : ℕ → ℝ) (i : Trip) := sign (key i)*sign i.2*y i.1.1*y i.1.2
def keys (S : Finset ℕ) := (triples S).image key
def fiber (S : Finset ℕ) (k : ℕ) := (triples S).filter (fun i ↦ key i = k)
def coeff (S : Finset ℕ) (y : ℕ → ℝ) (k : ℕ) := ∑ i ∈ fiber S k, wt i * val y i

lemma wt_nonneg (i : Trip) : 0 ≤ wt i := mult_nonneg _ _
lemma val_abs (y : ℕ → ℝ) (i : Trip) : |val y i| = |y i.1.1| * |y i.1.2| := by
  simp [val,abs_mul,abs_sign]

lemma val_sq (y : ℕ → ℝ) (i : Trip) : val y i ^ 2 = y i.1.1 ^ 2 * y i.1.2 ^ 2 := by
  rw [← sq_abs,val_abs,mul_pow,sq_abs,sq_abs]

lemma mem_triples {S : Finset ℕ} {i : Trip} :
    i ∈ triples S ↔ (i.1.1 ∈ S ∧ i.1.2 ∈ S) ∧ i.2 ∈ (Nat.gcd i.1.1 i.1.2).divisors := by
  rw [triples,mem_sigma,mem_product]

lemma sum_triples {E : Type*} [AddCommMonoid E] (S : Finset ℕ) (g : Trip → E) :
    (∑ i ∈ triples S, g i) =
    ∑ d ∈ S, ∑ f ∈ S, ∑ r ∈ (Nat.gcd d f).divisors, g ⟨(d,f),r⟩ := by
  rw [triples,sum_sigma,sum_product]

lemma sum_keys {E : Type*} [AddCommMonoid E] (S : Finset ℕ) (g : Trip → E) :
    (∑ k ∈ keys S, ∑ i ∈ fiber S k, g i) = ∑ i ∈ triples S, g i :=
  sum_fiberwise_of_maps_to (g := key) (fun _ hi ↦ mem_image_of_mem key hi) g

lemma sum_keys' {E : Type*} [AddCommMonoid E] (S : Finset ℕ) (g : ℕ → Trip → E) :
    (∑ k ∈ keys S, ∑ i ∈ fiber S k, g k i) = ∑ i ∈ triples S, g (key i) i := by
  rw [← sum_keys]
  apply sum_congr rfl
  intro k _
  apply sum_congr rfl
  intro i hi
  rw [(mem_filter.mp hi).2]

variable {S : Finset ℕ} {R : ℝ}

lemma Support.parts (h : Support S R) {d f : ℕ} (hd : d ∈ S) (hf : f ∈ S) : Parts d f :=
  ⟨(h _ hd).1,(h _ hf).1⟩

lemma Support.keys (h : Support S R) : Support (Ptwo.Bil.keys S) (R^2) := by
  intro k hk
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hk
  obtain ⟨⟨hd,hf⟩,hr⟩ := mem_triples.mp hi
  have u := h.parts hd hf
  refine ⟨u.sk hr, (Nat.cast_le.mpr (u.den_le hr)).trans ?_⟩
  rw [Nat.cast_mul, sq]
  exact mul_le_mul (h _ hd).2 (h _ hf).2 (by positivity)
    ((Nat.cast_nonneg _).trans (h _ hd).2)

def plus (S : Finset ℕ) (y : ℕ → ℝ) (x : ℝ) (a : ℕ) : ℂ :=
  ∑ k ∈ keys S, (coeff S y k : ℂ) * waveSum x a k

lemma plus_triples (S : Finset ℕ) (y : ℕ → ℝ) (x : ℝ) (a : ℕ) :
    plus S y x a =
      ∑ i ∈ triples S, ((wt i*val y i : ℝ):ℂ) * waveSum x a (key i) := by
  simp only [plus,coeff,Complex.ofReal_sum,sum_mul]
  exact sum_keys' S (fun k i ↦ ((wt i*val y i : ℝ):ℂ) * waveSum x a k)

theorem cost_error (hS : Support S R) (y : ℕ → ℝ) {x : ℝ} (hx : 1 ≤ x)
    {a : ℕ} (ha : 0 < a) :
    (((a:ℝ)*cost x a S y - sqNorm S y:ℝ):ℂ) =
      plus S y x a + conj (plus S y x a) := by
  rw [cost_form,plus_triples,sum_triples]
  simp only [Complex.ofReal_sum,map_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro d hd
  apply sum_congr rfl
  intro f hf
  have u := hS.parts hd hf
  rw [entry_sum u, mul_sum,Complex.ofReal_sum]
  apply sum_congr rfl
  intro r hr
  simp only [Complex.ofReal_mul,Complex.ofReal_sub,avg_ram_exact hx ha (u.sk hr),
    add_sub_cancel_left,wt,val,key,map_mul,Complex.conj_ofReal]
  ring

lemma cost_error_abs (hS : Support S R) (y : ℕ → ℝ) {x : ℝ} (hx : 1 ≤ x)
    {a : ℕ} (ha : 0 < a) :
    |(a:ℝ)*cost x a S y - sqNorm S y| ≤ 2 * ‖plus S y x a‖ := by
  rw [← Real.norm_eq_abs,← Complex.norm_real,cost_error hS y hx ha, two_mul]
  exact (norm_add_le _ _).trans_eq (by rw [RCLike.norm_conj])

lemma sqNorm_nonneg (S : Finset ℕ) (y : ℕ → ℝ) : 0 ≤ sqNorm S y :=
  sum_nonneg fun _ _ ↦ by positivity

private lemma schwarz_y (hS : Support S R) (y : ℕ → ℝ) :
    (∑ d ∈ S, (d:ℝ)*|y d|)^2 ≤ (∑ d ∈ S, (d:ℝ)^2/d.totient) * sqNorm S y := by
  let f := fun d : ℕ ↦ (d:ℝ)/Real.sqrt d.totient
  let g := fun d : ℕ ↦ |y d| * Real.sqrt d.totient
  have he : (∑ d ∈ S, (d:ℝ)*|y d|) = ∑ d ∈ S, f d*g d := by
    apply sum_congr rfl
    intro d hd
    have hp : 0 < Real.sqrt d.totient := Real.sqrt_pos.mpr
      (by exact_mod_cast Nat.totient_pos.mpr (hS.pos hd))
    unfold f g
    field_simp
  have h₁ : ∀ d, f d ^ 2 = (d:ℝ)^2/d.totient := by
    intro d
    unfold f
    rw [div_pow, Real.sq_sqrt (by positivity)]
  have h₂ : ∀ d, g d ^ 2 = (d.totient:ℝ)*y d^2 := by
    intro d
    unfold g
    rw [mul_pow,Real.sq_sqrt (by positivity),sq_abs,mul_comm]
  rw [he]
  simpa only [h₁,h₂,sqNorm] using sum_mul_sq_le_sq_mul_sq S f g

theorem coeff_first (hR : 0 ≤ R) (hS : Support S R) (y : ℕ → ℝ) :
    ∑ k ∈ keys S, (k:ℝ)*|coeff S y k| ≤ 2*R^2*sqNorm S y := by
  calc
    _ ≤ ∑ k ∈ keys S, ∑ i ∈ fiber S k, (k:ℝ) * |wt i*val y i| := by
      apply sum_le_sum
      intro k _
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by positivity)
    _ ≤ (∑ d ∈ S, (d:ℝ) * |y d|)^2 := by
      rw [sum_keys' S (fun k i ↦ (k:ℝ)*|wt i * val y i|),sum_triples,sq,sum_mul]
      apply sum_le_sum
      intro d hd
      rw [mul_sum]
      apply sum_le_sum
      intro f hf
      have hm := (hS.parts hd hf).moment_one
      refine le_trans ?_ ((mul_le_mul_of_nonneg_right hm
        (show 0 ≤ |y d| * |y f| by positivity)).trans_eq (by ring))
      rw [sum_mul]
      apply sum_le_sum
      intro r _
      rw [abs_mul,abs_of_nonneg (wt_nonneg _),val_abs]
      unfold wt key
      dsimp only
      exact le_of_eq (by ring)
    _ ≤ _ := (schwarz_y hS y).trans (mul_le_mul_of_nonneg_right
      (totient_sum hR hS) (sqNorm_nonneg _ _))

end Ptwo.Bil
