import Ptwo.BilK
import Ptwo.Bil
import Mathlib.Data.Finset.Sort
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.NumberTheory.Primorial

/-! A separate check using the literal indexed-prime definition in §4.
It also shows the general KBound abstraction has an attained least value. -/
noncomputable section
open Finset Ptwo
namespace PaperK

def p (i : ℕ) := Nat.nth Nat.Prime i
def Y (n : ℕ) : ℝ := ∏ i ∈ range n, (p i:ℝ)
def f (q : ℕ) := 3*(q:ℝ)/((q:ℝ)-1)
def first (n : ℕ) := ∏ i ∈ range n, f (p i)
def j (D : ℝ) : ℕ :=
  Nat.findGreatest (fun i => Y i ≤ Real.exp D) ⌊Real.exp D⌋₊
def K (D : ℝ) := first (j D)

lemma hp (i : ℕ) : (p i).Prime := Nat.prime_nth_prime i
lemma increasing : StrictMono p := Nat.nth_strictMono Nat.infinite_setOfPred_prime
lemma fac_one {q : ℕ} (hq : q.Prime) : 1 ≤ f q := by
  have h : 1 < (q:ℝ) := by exact_mod_cast hq.one_lt
  rw [f,le_div_iff₀ (by linarith : 0 < (q:ℝ)-1)]
  linarith
lemma fac_anti {q r : ℕ} (hq : q.Prime) (h : q ≤ r) : f r ≤ f q := by
  simpa [Bil.K.factor,f] using Bil.K.anti 0 1 hq.two_le h
lemma lower (n : ℕ) : (n:ℝ)+1 ≤ Y n := by
  induction n with
  | zero => simp [Y]
  | succ n ih =>
    have ht : (2:ℝ) ≤ p n := by exact_mod_cast (hp n).two_le
    rw [Y,prod_range_succ,← Y]
    push_cast
    nlinarith

theorem index_spec {D : ℝ} (hd : 0 ≤ D) : Y (j D) ≤ Real.exp D ∧
    ∀ m, Y m ≤ Real.exp D → m ≤ j D := by
  refine ⟨Nat.findGreatest_spec (P:=fun i => Y i ≤ Real.exp D) (Nat.zero_le ⌊Real.exp D⌋₊) ?_,?_⟩
  · simpa [Y] using Real.one_le_exp hd
  · intro m h
    exact Nat.le_findGreatest (Nat.le_floor (by linarith [lower m])) h

def selectP (s : Finset ℕ) (i : Fin s.card) : ℕ := ↑(s.orderIsoOfFin rfl i)

lemma selge (s : Finset ℕ) (h : ∀ q ∈ s, Nat.Prime q) (n : ℕ) (hn : n < s.card) :
    p n ≤ selectP s ⟨n,hn⟩ := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [p,Nat.nth_eq_sInf]
    refine csInf_le (by simp) ⟨h _ (s.orderIsoOfFin rfl ⟨n,hn⟩).property,?_⟩
    intro k hk
    refine (ih k hk (hk.trans hn)).trans_lt ?_
    exact (s.orderIsoOfFin rfl).strictMono (show (⟨k,hk.trans hn⟩ : Fin s.card) < ⟨n,hn⟩ from hk)

lemma transcribe (s : Finset ℕ) (g : ℕ → ℝ) :
    (∏ i : Fin s.card, g (selectP s i)) = ∏ q ∈ s, g q :=
  ((s.orderIsoOfFin rfl).toEquiv.prod_comp (fun q => g q.val)).trans (prod_finset_coe g s)

lemma dominate (s : Finset ℕ) (h : ∀ q ∈ s, Nat.Prime q) :
    Y s.card ≤ (∏ q ∈ s, (q:ℝ)) ∧ (∏ q ∈ s, f q) ≤ first s.card := by
  constructor
  · rw [Y,← Fin.prod_univ_eq_prod_range,← transcribe s (fun q => (q:ℝ))]
    exact prod_le_prod (fun _ _ => Nat.cast_nonneg _) (fun i _ => Nat.cast_le.mpr (selge s h i i.isLt))
  · rw [first,← Fin.prod_univ_eq_prod_range,← transcribe s f]
    exact prod_le_prod (fun i _ => zero_le_one.trans (fac_one (h _ (s.orderIsoOfFin rfl i).property)))
      (fun i _ => fac_anti (hp i) (selge s h i i.isLt))

lemma identity {n : ℕ} (hn : Squarefree n) :
    (∏ q ∈ n.primeFactors, f q) = 3^n.primeFactors.card*(n:ℝ)/n.totient := by
  simpa [Bil.K.factor, f] using Bil.K.product_identity hn 0 1

lemma admissible {R : ℝ} (hR : 1 ≤ R) : KBound R (K (Real.log (R^2))) := by
  intro n hn hnr
  have ht : 0 < (n.totient:ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero hn.ne_zero)
  have hr2 : 1 ≤ R^2 := one_le_pow₀ hR
  obtain ⟨hs,hf⟩ := dominate n.primeFactors (fun _ h => (Nat.mem_primeFactors.mp h).1)
  rw [← Nat.cast_prod,Nat.prod_primeFactors_of_squarefree hn] at hs
  rw [← div_le_iff₀ ht,← identity hn]
  have hl := (index_spec (Real.log_nonneg hr2)).2 n.primeFactors.card
    (by rw [Real.exp_log (by linarith)];exact hs.trans hnr)
  exact hf.trans <| prod_le_prod_of_subset_of_one_le (range_mono hl)
    (fun i _ => zero_le_one.trans (fac_one (hp i))) (fun i _ _ => fac_one (hp i))

lemma realized (m : ℕ) : ∃ n : ℕ, Squarefree n ∧ (n:ℝ) = Y m ∧
    first m = 3^n.primeFactors.card*(n:ℝ)/n.totient := by
  let s := (range m).image p
  let n := ∏ q ∈ s, q
  have hs : ∀ q ∈ s, Nat.Prime q := by
    intro q hq
    obtain ⟨i,_,rfl⟩ := mem_image.mp hq
    exact hp i
  have hn : Squarefree n := by
    refine Finset.squarefree_prod_of_pairwise_isCoprime (fun a ha b hb hab => ?_)
      (fun q hq => (hs q hq).squarefree)
    change IsRelPrime a b
    rw [← Nat.coprime_iff_isRelPrime]
    exact (Nat.coprime_primes (hs a ha) (hs b hb)).mpr hab
  have hd : n.primeFactors = s := Nat.primeFactors_prod hs
  refine ⟨n,hn,?_,?_⟩
  · unfold n s Y
    rw [Nat.cast_prod,prod_image increasing.injective.injOn]
  · rw [← identity hn,hd]
    exact (prod_image (f:=f) increasing.injective.injOn).symm

theorem least {R B : ℝ} (hR : 1 ≤ R) : KBound R B ↔ K (Real.log (R^2)) ≤ B := by
  refine ⟨?_,(admissible hR).mono⟩
  intro hk
  obtain ⟨n,hn,hx,hf⟩ := realized (j (Real.log (R^2)))
  have hr2 : 1 ≤ R^2 := one_le_pow₀ hR
  have he := (index_spec (Real.log_nonneg hr2)).1
  rw [Real.exp_log (by linarith),← hx] at he
  have ht : 0 < (n.totient:ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero hn.ne_zero)
  rw [K,hf,div_le_iff₀ ht]
  exact hk n hn he

theorem below_envelope {R : ℝ} (hR : 1 ≤ R) :
    K (Real.log (R^2)) ≤ kEnvelope R :=
  (least hR).mp (kBound_envelope hR)

theorem original_growth {D : ℝ} (hd : 0 ≤ D) : K D < Real.exp (9+D/4) := by
  let r := Real.exp (D/2)
  have hr : 1 ≤ r := Real.one_le_exp (by positivity)
  have he := (least hr).mp (kBound_quarter hr)
  rw [Real.log_pow,show Real.log r = D/2 from Real.log_exp _,Nat.cast_ofNat,
    show 2*(D/2) = D by ring] at he
  exact he.trans_lt (Real.exp_lt_exp.mpr (by linarith))


def E (h P D : ℝ) :=
  let z := Real.log (h/P)
  Real.sqrt (12/Real.log P * (8*Real.exp (D-2*z)*K D +
    100000*Real.exp (2*(D-z))*(Real.sqrt h/P + Real.exp D*Real.sqrt P/h)))

lemma error {h P R : ℝ} (hh : 0 < h) (hp : 0 < P) (hr : 1 ≤ R) :
    E h P (Real.log (R^2)) =
      Real.sqrt (bilErrorSq h P R (K (Real.log (R^2)))) := by
  have hr2 : 0 < R^2 := by have := zero_lt_one.trans_le hr; positivity
  have hz : 0 < h/P := div_pos hh hp
  unfold E bilErrorSq
  dsimp only
  have e2 (v : ℝ) : Real.exp (2*v) = Real.exp v ^ 2 := by
    rw [two_mul,Real.exp_add,sq]
  simp only [e2, Real.exp_sub,Real.exp_log hr2,Real.exp_log hz]
  congr 1
  ring

theorem common_square (x P R : ℝ) (A S : Finset ℕ) (y : ℕ → ℝ)
    (hx : 1 ≤ x) (hp : 0 < P) (hu : 100 ≤ Real.log P) (hr : 1 ≤ R)
    (ha : ∀ q ∈ A, q.Prime ∧ P ≤ (q:ℝ) ∧ (q:ℝ) ≤ 2*P)
    (hs : ∀ d ∈ S, Squarefree d ∧ (d:ℝ) ≤ R) :
    |(∑ q ∈ A, cost x q S y) - sqNorm S y * ∑ q ∈ A, 1 / (q:ℝ)| ≤
      sqNorm S y * E (H x) P (Real.log (R^2)) := by
  have hK : 0 < K (Real.log (R^2)) := by
    unfold K first
    exact prod_pos fun i _ => zero_lt_one.trans_le (fac_one (PaperK.hp i))
  rw [error (show 0 < H x by unfold H; linarith) hp hr]
  exact bilinearBound x P R _ A S y hx hp hu hr hK (admissible hr) ha hs

#print axioms common_square

#print axioms index_spec
#print axioms admissible
#print axioms least
#print axioms below_envelope
#print axioms original_growth
end PaperK
