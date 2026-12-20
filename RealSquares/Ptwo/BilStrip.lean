import Ptwo.BilFirst

/-! The reciprocal phase is treated by its actual finite differences.
No differentiable exponential-sum estimate is assumed. -/
noncomputable section
open Finset Real
open scoped BigOperators ComplexConjugate
namespace Ptwo.Bil
open Trig

def rate (A : ℝ) (n : ℕ) : ℝ := A / ((n:ℝ)*(n+1))
def signal (A : ℝ) (n : ℕ) : ℂ := wave (A/n)

structure Located (P : ℝ) (n : ℕ) : Prop where
  lo : P ≤ (n:ℝ)
  hi : (n:ℝ) ≤ 2*P

lemma located_interval {P : ℝ} {a b n : ℕ} (ha : P ≤ (a:ℝ)) (hb : (b:ℝ) ≤ 2*P)
    (hn : n ∈ Icc a b) : Located P n :=
  ⟨ha.trans (Nat.cast_le.mpr (mem_Icc.mp hn).1),
    (Nat.cast_le.mpr (mem_Icc.mp hn).2).trans hb⟩

lemma signal_norm (A : ℝ) (n : ℕ) : ‖signal A n‖ = 1 := norm_wave _

lemma signal_step (A : ℝ) {n : ℕ} (hn : 0 < n) (q : ℕ) :
    signal A (n+1) = signal A n * wave (-(rate A n-q)) := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have he : A/((n:ℝ)+1) = A/n + -rate A n := by
    unfold rate
    field_simp
    ring
  rw [signal,signal,Nat.cast_add_one,he,wave_add,show -(rate A n-q) = -rate A n+q by ring,
    wave_add,wave_nat,mul_one]

variable {P s : ℝ} {n m : ℕ}

lemma rate_bound (hp : 1 ≤ P) (hn : Located P n) :
    rate (s^2*P) n ≤ s^2/P := by
  have hp0 := zero_lt_one.trans_le hp
  have h := hp0.trans_le hn.lo
  unfold rate
  calc
    _ ≤ (s^2*P) / (P*P) := by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      exact mul_le_mul hn.lo (by linarith [hn.lo]) hp0.le h.le
    _ = _ := by field_simp

lemma rate_gap (hp : 1 ≤ P) (hn : Located P n) (hm : Located P m) (h : n ≤ m) :
    s^2 * ((m:ℝ)-n) / (14*P^2) ≤ rate (s^2*P) n - rate (s^2*P) m := by
  have hp0 := zero_lt_one.trans_le hp
  have hn0 := hp0.trans_le hn.lo
  have hm0 := hp0.trans_le hm.lo
  have hmn := sub_nonneg.mpr (Nat.cast_le.mpr h : (n:ℝ) ≤ m)
  have hu : (n:ℝ) ≤ 3*P := by linarith [hn.hi]
  have hu' : (n:ℝ)+1 ≤ 3*P := by linarith [hn.hi]
  have hv : (m:ℝ) ≤ 3*P := by linarith [hm.hi]
  have hv' : (m:ℝ)+1 ≤ 3*P := by linarith [hm.hi]
  let N := s^2*P*((m:ℝ)-n)
  have hN : 0 ≤ N := by unfold N; positivity
  calc
    _ ≤ N / (3*P*(3*P)*(3*P)) + N / (3*P*(3*P)*(3*P)) := by
      unfold N
      field_simp
      linarith [mul_nonneg (sq_nonneg s) hmn]
    _ ≤ N / (n*(m:ℝ)*(n+1)) + N / (m*((n:ℝ)+1)*(m+1)) := by
      apply add_le_add
      · exact div_le_div_of_nonneg_left hN (by positivity) (by gcongr)
      · exact div_le_div_of_nonneg_left hN (by positivity) (by gcongr)
    _ = _ := by
      unfold N rate
      field_simp
      ring

lemma rate_anti (hp : 1 ≤ P) (hn : Located P n) (hm : Located P m) (h : n ≤ m) :
    rate (s^2*P) m ≤ rate (s^2*P) n := by
  have hmn := sub_nonneg.mpr (Nat.cast_le.mpr h : (n:ℝ) ≤ m)
  exact sub_nonneg.mp (le_trans (by positivity) (rate_gap hp hn hm h))

lemma card_span (A : Finset ℕ) {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ i ∈ A, ∀ j ∈ A, i ≤ j → (j:ℝ)-i ≤ K) : (A.card:ℝ) ≤ K+1 := by
  by_cases hA : A.Nonempty
  · let i := A.min' hA
    let j := A.max' hA
    have hi := A.min'_mem hA
    have hj := A.max'_mem hA
    have hij : i ≤ j := A.min'_le _ hj
    have hsub : A ⊆ Icc i j :=
      fun k hk ↦ mem_Icc.mpr ⟨A.min'_le k hk,A.le_max' k hk⟩
    refine (Nat.cast_le.mpr (card_le_card hsub)).trans ?_
    rw [Nat.card_Icc,Nat.cast_sub (by omega),Nat.cast_add_one]
    linarith [h i hi j hj hij]
  · rw [not_nonempty_iff_eq_empty.mp hA,card_empty,Nat.cast_zero]
    linarith

lemma signal_trivial (A : ℝ) (I : Finset ℕ) :
    ‖∑ n ∈ I, signal A n‖ ≤ I.card := by
  simpa only [signal_norm,sum_const,nsmul_eq_mul,mul_one] using
    norm_sum_le I (signal A)

lemma near_strip (hp : 1 ≤ P) (hs : 0 < s) (hs' : s ≤ P) (I : Finset ℕ)
    (hI : ∀ n ∈ I, Located P n) (u : ℝ)
    (h : ∀ n ∈ I, u ≤ rate (s^2*P) n ∧ rate (s^2*P) n ≤ u+s/(4*P)) :
    ‖∑ n ∈ I, signal (s^2*P) n‖ ≤ 4.5*(P/s) := by
  have hp0 := zero_lt_one.trans_le hp
  have h1 : 1 ≤ P/s := (one_le_div hs).mpr hs'
  refine (signal_trivial _ _).trans ?_
  refine le_trans (card_span I (by positivity : 0 ≤ 3.5*(P/s)) ?_) (by linarith)
  intro n hn m hm hnm
  have hgap := rate_gap (s:=s) hp (hI _ hn) (hI _ hm) hnm
  have hle : s^2*((m:ℝ)-n)/(14*P^2) ≤ s/(4*P) := by
    linarith [(h n hn).2,(h m hm).1]
  field_simp at hle ⊢
  linarith

lemma good_strip (hp : 1 ≤ P) (hs : 0 < s) (hs' : s ≤ P) (I : Finset ℕ) (q : ℕ)
    (hI : ∀ n ∈ I, Located P n)
    (hconv : ∀ i ∈ I, ∀ j ∈ I, ∀ n, i ≤ n → n ≤ j → n ∈ I)
    (h : ∀ n ∈ I, q+s/(4*P) ≤ rate (s^2*P) n ∧ rate (s^2*P) n ≤ q+1-s/(4*P)) :
    ‖∑ n ∈ I, signal (s^2*P) n‖ ≤ 5*(P/s) := by
  have hp0 := zero_lt_one.trans_le hp
  by_cases hn : I.Nonempty
  · let a := I.min' hn
    let b := I.max' hn
    have ha : a ∈ I := I.min'_mem hn
    have hb : b ∈ I := I.max'_mem hn
    have hab : a ≤ b := I.min'_le _ hb
    have he : I = Icc a b := by
      ext n
      simp only [mem_Icc]
      exact ⟨fun h ↦ ⟨I.min'_le _ h,I.le_max' _ h⟩,
        fun h ↦ hconv a ha b hb n h.1 h.2⟩
    rw [he]
    have hδ : 0 < s/(4*P) := by positivity
    refine le_trans (first_difference (signal (s^2*P)) (fun n ↦ rate (s^2*P) n - q)
      hδ hab (signal_norm _) ?_ ?_ ?_) ?_
    · intro n hn
      rw [← he] at hn
      have hn0 := hp0.trans_le (hI n hn).lo
      exact signal_step _ (by exact_mod_cast hn0) _
    · intro n hn
      rw [← he] at hn
      constructor <;> linarith [(h n hn).1,(h n hn).2]
    · intro n hna hnb
      have h₁ : n ∈ I := by rw [he]; exact mem_Icc.mpr (by omega)
      have h₂ : n+1 ∈ I := by rw [he]; exact mem_Icc.mpr (by omega)
      exact sub_le_sub (rate_anti hp (hI n h₁) (hI (n+1) h₂) (by omega)) le_rfl
    · have h1 : 1 ≤ P/s := (one_le_div hs).mpr hs'
      rw [show 1/(s/(4*P)) = 4*(P/s) by field_simp]
      linarith
  · rw [not_nonempty_iff_eq_empty.mp hn,sum_empty,norm_zero]
    positivity

end Ptwo.Bil
