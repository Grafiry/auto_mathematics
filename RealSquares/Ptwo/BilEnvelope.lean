import Ptwo.BilHat
import Ptwo.BilStrip

/-! A Lipschitz estimate for the rescaled Fourier weights throughout
the averaging interval. -/
noncomputable section
open Real Finset
namespace Ptwo.Bil
open Trig

def V (t : ℝ) : ℝ := min 1 ((2/t)^2)
def amp (P t : ℝ) (n : ℕ) : ℝ := P/n * hat (t*P/n)

lemma V_nonneg (t : ℝ) : 0 ≤ V t := le_min zero_le_one (sq_nonneg _)
lemma V_le (t : ℝ) : V t ≤ 1 := min_le_left _ _

lemma V_one {t : ℝ} (ht : 0 < t) (ht' : t ≤ 2) : V t = 1 :=
  min_eq_left (one_le_pow₀ ((one_le_div ht).mpr ht'))

lemma V_lower {t y : ℝ} (ht : 0 < t) (hy : 1 ≤ y) (h : t/2 ≤ y) : 1/y^2 ≤ V t := by
  have hy0 := zero_lt_one.trans_le hy
  apply le_min
  · exact (div_le_one (by positivity)).mpr (one_le_pow₀ hy)
  · have hl : 1/y ≤ 2/t := by rw [div_le_div_iff₀ hy0 ht]; linarith
    simpa only [div_pow,one_pow] using pow_le_pow_left₀ (by positivity) hl 2

lemma hat_V {t y : ℝ} (ht : 0 < t) (h : t/2 ≤ y) : |hat y| ≤ V t := by
  rcases le_total y 1 with h1|h1
  · rw [V_one ht (by linarith)]
    exact hat_le _
  have hy0 := zero_lt_one.trans_le h1
  refine le_trans ?_ (V_lower ht h1 h)
  rw [le_div_iff₀ (by positivity)]
  have hb := hat_cubic_pos hy0
  have hpow : y^2 ≤ y^3 := by nlinarith [mul_le_mul_of_nonneg_right h1 (sq_nonneg y)]
  linarith [mul_le_mul_of_nonneg_right hpow (abs_nonneg (hat y))]

lemma carrier_lipschitz {t y z : ℝ} (ht : 0 < t) (h : t/2 ≤ y) (hyz : y ≤ z) :
    |carrier y - carrier z| ≤ 8 * V t * (z-y) := by
  rcases le_total y 1 with h1|h1
  · rw [V_one ht (by linarith),mul_one]
    exact carrier_lipschitz_small (by linarith) h1 hyz
  have hy0 := zero_lt_one.trans_le h1
  have hgap := sub_nonneg.mpr hyz
  calc
    _ ≤ 1/y^2*(z-y) := by
      rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ (by positivity),mul_comm]
      exact carrier_lipschitz_large h1 hyz
    _ ≤ _ := mul_le_mul_of_nonneg_right ((V_lower ht h1 h).trans
      (le_mul_of_one_le_left (V_nonneg _) (by norm_num))) hgap

variable {P t u : ℝ} {n : ℕ}

lemma amp_bound (hp : 1 ≤ P) (ht : 0 < t) (hn : Located P n) :
    |amp P t n| ≤ V t := by
  have hp0 := zero_lt_one.trans_le hp
  have hn0 := hp0.trans_le hn.lo
  have hy : t/2 ≤ t*P/n := by
    rw [div_le_div_iff₀ (by norm_num) hn0]
    linarith [mul_le_mul_of_nonneg_left hn.hi ht.le]
  rw [amp,abs_mul,abs_of_pos (div_pos hp0 hn0)]
  exact (mul_le_of_le_one_left (abs_nonneg _) ((div_le_one hn0).mpr hn.lo)).trans (hat_V ht hy)

lemma amp_diff (hp : 1 ≤ P) (ht : 0 < t) (hn : Located P n) (hm : Located P (n+1)) :
    |amp P t (n+1) - amp P t n| ≤ 8 * V t / P := by
  have hp0 := zero_lt_one.trans_le hp
  have hn0 := hp0.trans_le hn.lo
  have hm0 := hp0.trans_le hm.lo
  have hy : t/2 ≤ t*P/((n+1:ℕ):ℝ) := by
    rw [div_le_div_iff₀ (by norm_num) hm0]
    linarith [mul_le_mul_of_nonneg_left hm.hi ht.le]
  have hyz : t*P/((n+1:ℕ):ℝ) ≤ t*P/n :=
    div_le_div_of_nonneg_left (by positivity) hn0 (by push_cast;linarith)
  have hgap : t*P/n - t*P/((n+1:ℕ):ℝ) ≤ t/P := by
    rw [Nat.cast_add_one]
    calc
      _ = t*P/(n*((n:ℝ)+1)) := by field_simp;ring
      _ ≤ t*P/(P*P) := by
        apply div_le_div_of_nonneg_left (by positivity) (by positivity)
        exact mul_le_mul hn.lo (by linarith [hn.lo]) hp0.le hn0.le
      _ = _ := by field_simp
  have hid : ∀ n : ℕ, t*amp P t n = carrier (t*P/n) := by
    intro i
    unfold amp carrier
    ring
  apply (mul_le_mul_iff_right₀ ht).mp
  rw [show t * |amp P t (n+1)-amp P t n| = |t*(amp P t (n+1)-amp P t n)| by
    rw [abs_mul,abs_of_pos ht],mul_sub,hid,hid]
  refine (carrier_lipschitz ht hy hyz).trans ?_
  exact (mul_le_mul_of_nonneg_left hgap (mul_nonneg (by norm_num) (V_nonneg _))).trans_eq
    (by ring)

lemma product_bound (hp : 1 ≤ P) (ht : 0 < t) (hu : 0 < u) (hn : Located P n) :
    |amp P t n * amp P u n| ≤ V t * V u := by
  rw [abs_mul]
  exact mul_le_mul (amp_bound hp ht hn) (amp_bound hp hu hn) (abs_nonneg _) (V_nonneg _)

lemma product_diff (hp : 1 ≤ P) (ht : 0 < t) (hu : 0 < u)
    (hn : Located P n) (hm : Located P (n+1)) :
    |amp P t (n+1)*amp P u (n+1) - amp P t n*amp P u n| ≤ 16*(V t*V u)/P := by
  have hp0 := zero_lt_one.trans_le hp
  have ht0 := V_nonneg t
  have hu0 := V_nonneg u
  rw [show amp P t (n+1)*amp P u (n+1) - amp P t n*amp P u n =
    (amp P t (n+1)-amp P t n)*amp P u (n+1) + amp P t n*(amp P u (n+1)-amp P u n) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  exact (add_le_add
    (mul_le_mul (amp_diff hp ht hn hm) (amp_bound hp hu hm) (abs_nonneg _) (by positivity))
    (mul_le_mul (amp_bound hp ht hn) (amp_diff hp hu hn hm) (abs_nonneg _) ht0)).trans_eq
      (by ring)

end Ptwo.Bil
