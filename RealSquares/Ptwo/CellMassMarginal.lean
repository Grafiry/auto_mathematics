import Ptwo.CellMassState

/-! Propagation of the total, single and joint marginals. -/

noncomputable section
open Finset
namespace Ptwo.CellMass

variable {j : ℝ → ℝ} {S : Finset ℕ} {f : ℕ → ℝ → ℝ} {R r : ℝ} {p q n : ℕ}

theorem new_mass (hj : Profile j) (h : State j (below p) (T p) R S f)
    (hp : p.Prime) (hn : R ≤ n*T p) (hr : r ≤ R) :
    gain n (T p) (marg S f 1) (right p) r = F j (right p) r - F j (T p) r := by
  have ht := T_pos p
  have hc := marg_cont h.cont 1
  have hb : r-0 ≤ n*T p := by rw [sub_zero]; exact hr.trans hn
  have he := gain_profile hj ht (right_gt hp).le hb
  simp only [sub_zero] at he
  refine le_antisymm ?_ ?_
  · rw [← he]
    exact gain_mono ht (right_gt hp).le hc (F_cont hj _)
      (fun t htr => (h.stats.total t (htr.trans ((sub_le_self _ ht.le).trans hr))).le) n
  · rw [← he]
    exact gain_mono ht (right_gt hp).le (F_cont hj _) hc
      (fun t htr => (h.stats.total t (htr.trans ((sub_le_self _ ht.le).trans hr))).ge) n

theorem new_pair (hj : Profile j) (h : State j (below p) (T p) R S f)
    (hp : p.Prime) (hn : R ≤ n*T p)
    (hq : q ∈ below p) (h₃ : 3 ≤ q) (hr : r ≤ R) :
    F j (right p) (r-(right p+right q)) ≤
      marg (adjoin p S) (update n p f) (p*q) r := by
  rw [marg_new hp.pos (prime_fresh h hp) h.cont,
    show r-(right p+right q) = r-right q-right p by ring]
  exact new_factor_lower hj hp (marg_cont h.cont q) (hr.trans hn)
    (right_pos (mem_below.mp hq).2).le
    (fun t ht => h.stats.lower q hq h₃ t (ht.trans hr))

theorem stats_step (hj : Profile j) (h : State j (below p) (T p) R S f)
    (hp : p.Prime) (hn : R ≤ n*T p) :
    Stats j (insert p (below p)) (right p) R (adjoin p S) (update n p f) := by
  have hs := prime_fresh h hp
  have he (r : ℝ) (hr : r ≤ R) :
      marg (adjoin p S) (update n p f) p r = p * (F j (right p) r - F j (T p) r) := by
    have h' := marg_new hp.pos hs h.cont 1 n r
    rw [Nat.mul_one,new_mass hj h hp hn hr] at h'
    exact h'
  constructor
  · intro r hr
    rw [marg_old hp.pos hs h.cont (Nat.coprime_one_left p), new_mass hj h hp hn hr,
      h.stats.total r hr, add_sub_cancel]
  · intro q hq hq₃ r hr
    rcases mem_insert.mp hq with hq|hq
    · subst q
      rw [he r hr]
      exact (cell_gain hj hp r).1
    rw [marg_old hp.pos hs h.cont (earlier_coprime hp hq)]
    exact transfer_lower hj (T_pos _) (right_gt hp).le (marg_cont h.cont q)
      (hr.trans hn) (right_pos (mem_below.mp hq).2).le
      (fun t ht => h.stats.lower q hq hq₃ t (ht.trans hr))
  · intro q hq hq₃ r hr
    rcases mem_insert.mp hq with hq|hq
    · subst q
      rw [he r hr]
      exact (cell_gain hj hp r).2
    rw [marg_old hp.pos hs h.cont (earlier_coprime hp hq)]
    exact transfer_hi hj (T_pos _) (right_gt hp).le (marg_cont h.cont q)
      (hr.trans hn) (T_pos _).le
      (fun t ht => h.stats.upper q hq hq₃ t (ht.trans hr))
  · intro q hq v hv hne hq₃ hv₃ r hr
    rcases mem_insert.mp hq with hq|hq
    · subst q
      exact new_pair hj h hp hn (mem_of_mem_insert_of_ne hv hne.symm) hv₃ hr
    rcases mem_insert.mp hv with hv|hv
    · subst v
      rw [Nat.mul_comm q p, add_comm (right q)]
      exact new_pair hj h hp hn hq hq₃ hr
    have hcop := (earlier_coprime hp hq).mul_left (earlier_coprime hp hv)
    rw [marg_old hp.pos hs h.cont hcop]
    have hpos := add_nonneg (right_pos (mem_below.mp hq).2).le
      (right_pos (mem_below.mp hv).2).le
    exact transfer_lower hj (T_pos _) (right_gt hp).le (marg_cont h.cont _) (hr.trans hn)
      hpos (fun t ht => h.stats.pair q hq v hv hne hq₃ hv₃ t (ht.trans hr))

end Ptwo.CellMass
