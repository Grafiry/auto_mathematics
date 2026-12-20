import SqrtBound.AmplitudeDefs
import SqrtBound.Exponents
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.FieldSimp

/-! Exact powers, including the conversions between natural and real scales. -/

noncomputable section
open Finset
namespace RootSieve

structure Frame where
  T : ℝ
  p : Exps
  M : ℕ
  N : ℕ
  D : ℕ
  K : ℕ
  x : ℝ
  T1 : 1 < T
  Mpow : (M:ℝ) = T^p.m
  Npow : (N:ℝ) = T^p.b
  Dpow : (D:ℝ) = T^p.g
  Kpow : (K:ℝ) = T^p.κ
  xlo : T^2/2 ≤ x
  xhi : x ≤ 2*T^2

theorem exps_exists {T η : ℝ} (hT : 1 < T) (hη : 0 < η) (hη' : η < 1/100)
    {M N D K : ℕ} (hM : 1 ≤ M) (hN : 1 ≤ N) (hM' : (M:ℝ) ≤ limitM T η)
    (hN' : (N:ℝ) ≤ limitN T η) (hH : 1 ≤ height T η M N)
    (hD : 1 ≤ D) (hD' : D ≤ N) (hK : 1 ≤ K)
    (hK' : (K:ℝ) ≤ height T η M N * ((N:ℝ)/D)) :
    ∃ p : Exps, p.η = η ∧ (M:ℝ) = T^p.m ∧ (N:ℝ) = T^p.b ∧
      (D:ℝ) = T^p.g ∧ (K:ℝ) = T^p.κ := by
  have hT₀ : 0 < T := zero_lt_one.trans hT
  let b := Real.logb T N
  let Δ := 1-η-Real.logb T M
  let g := Real.logb T D
  let κ := Real.logb T K
  let σ := 2*b - Δ - g - κ
  have en : T^b = (N:ℝ) := Real.rpow_logb hT₀ hT.ne' (by positivity)
  have em : T^(1-η-Δ) = (M:ℝ) := by
    dsimp [Δ]
    rw [sub_sub_cancel]
    exact Real.rpow_logb hT₀ hT.ne' (by positivity)
  have ed : T^g = (D:ℝ) := Real.rpow_logb hT₀ hT.ne' (by positivity)
  have ek : T^κ = (K:ℝ) := Real.rpow_logb hT₀ hT.ne' (by positivity)
  have eh : T^(b-Δ) = height T η M N := by
    rw [show b-Δ = 1-η-Δ+b-(1-η) by ring, Real.rpow_sub hT₀, Real.rpow_add hT₀, em, en]
    rfl
  have hb : b ≤ 1/3-6*η := (Real.rpow_le_rpow_left_iff hT).mp (en.trans_le hN')
  have hd : η ≤ Δ := by
    have hl : 1-η-Δ ≤ 1-2*η := (Real.rpow_le_rpow_left_iff hT).mp (em.trans_le hM')
    linarith only [hl]
  have hd' : Δ ≤ b := by
    have hh : T^(0:ℝ) ≤ T^(b-Δ) := by rw [Real.rpow_zero, eh]; exact hH
    exact sub_nonneg.mp ((Real.rpow_le_rpow_left_iff hT).mp hh)
  have hg : 0 ≤ g := by
    rw [← Real.rpow_le_rpow_left_iff hT, Real.rpow_zero, ed]
    exact_mod_cast hD
  have hg' : g ≤ b := by
    rw [← Real.rpow_le_rpow_left_iff hT, ed, en]
    exact_mod_cast hD'
  have hk : 0 ≤ κ := by
    rw [← Real.rpow_le_rpow_left_iff hT, Real.rpow_zero, ek]
    exact_mod_cast hK
  have hs : 0 ≤ σ := by
    apply sub_nonneg.mpr
    rw [← Real.rpow_le_rpow_left_iff hT, ek, show 2*b-Δ-g = (b-Δ)+(b-g) by ring,
      Real.rpow_add hT₀, eh, Real.rpow_sub hT₀, en, ed]
    exact hK'
  have sk : 2*b-Δ-g-σ = κ := sub_sub_cancel _ _
  exact ⟨⟨η,b,Δ,g,σ,hη,hη',hb,hd,hd',hg,hg',hs,sk.symm ▸ hk⟩, rfl, em.symm, en.symm,
    ed.symm, (congrArg (fun y : ℝ => T^y) sk |>.trans ek).symm⟩

namespace Frame
variable (s : Frame)
def H₀ := s.T^s.p.h
def H := ⌊s.H₀⌋₊
def R := s.T^s.p.r
def C := s.T^s.p.c
def F := s.T^s.p.f
def L := s.T^s.p.l
def W := s.T^s.p.w
def ρ := s.T^s.p.ρ
def Q₀ := s.T^s.p.q
def Q := ⌊s.Q₀⌋₊

theorem Tpos : 0 < s.T := zero_lt_one.trans s.T1
theorem Mpos : 0 < (s.M:ℝ) := s.Mpow ▸ Real.rpow_pos_of_pos s.Tpos _
theorem Npos : 0 < (s.N:ℝ) := s.Npow ▸ Real.rpow_pos_of_pos s.Tpos _
theorem Dpos : 0 < (s.D:ℝ) := s.Dpow ▸ Real.rpow_pos_of_pos s.Tpos _
theorem Kpos : 0 < (s.K:ℝ) := s.Kpow ▸ Real.rpow_pos_of_pos s.Tpos _
theorem M1 : 1 ≤ s.M := by have := s.Mpos; exact_mod_cast this
theorem N1 : 1 ≤ s.N := by have := s.Npos; exact_mod_cast this
theorem D1 : 1 ≤ s.D := by have := s.Dpos; exact_mod_cast this
theorem K1 : 1 ≤ s.K := by have := s.Kpos; exact_mod_cast this
theorem xPos : 0 < s.x := lt_of_lt_of_le (by have := s.Tpos; positivity) s.xlo
theorem H₁ : 1 ≤ s.H₀ := Real.one_le_rpow s.T1.le s.p.h_nonneg
theorem H1 : 1 ≤ s.H := (Nat.one_le_floor_iff _).mpr s.H₁
theorem Hle : (s.H:ℝ) ≤ s.H₀ := Nat.floor_le (zero_le_one.trans s.H₁)
theorem Hpos : 0 < s.H₀ := zero_lt_one.trans_le s.H₁
theorem R1 : 1 ≤ s.R := Real.one_le_rpow s.T1.le s.p.r_nonneg
theorem Rpos : 0 < s.R := zero_lt_one.trans_le s.R1
theorem Cpos : 0 < s.C := Real.rpow_pos_of_pos s.Tpos _
theorem F1 : 1 ≤ s.F := Real.one_le_rpow s.T1.le (by linarith only [s.p.f_lower, s.p.hη])
theorem Fpos : 0 < s.F := zero_lt_one.trans_le s.F1
theorem Lpos : 0 < s.L := Real.rpow_pos_of_pos s.Tpos _
theorem Wpos : 0 < s.W := Real.rpow_pos_of_pos s.Tpos _
theorem ρpos : 0 < s.ρ := Real.rpow_pos_of_pos s.Tpos _
theorem qPos : 0 < s.Q₀ := Real.rpow_pos_of_pos s.Tpos _

theorem H_eq : s.H₀ = height s.T s.p.η s.M s.N := by
  unfold H₀ height Exps.h
  rw [s.Mpow, s.Npow, ← Real.rpow_add s.Tpos, ← Real.rpow_sub s.Tpos]
  unfold Exps.m Exps.t
  congr 1
  ring

theorem R_eq : s.R = s.N / (s.D:ℝ) := by
  rw [R, Exps.r, Real.rpow_sub s.Tpos, s.Npow, s.Dpow]
theorem C_eq : s.C = (s.N:ℝ)^2 / s.D := by
  rw [C, Exps.c, Real.rpow_sub s.Tpos, s.Npow, s.Dpow, mul_comm (2:ℝ)]
  exact congrArg (· / s.T^s.p.g) (by simpa using Real.rpow_mul_natCast s.Tpos.le s.p.b 2)
theorem C_DR : s.C = (s.D:ℝ)*s.R^2 := by
  have := s.Dpos
  rw [s.C_eq, s.R_eq]
  field_simp
theorem L_eq : s.L = s.F / s.M := by
  rw [L, Exps.l, Real.rpow_sub s.Tpos, s.Mpow, F]
theorem F_eq : s.F = s.T^2 * s.K / ((s.M:ℝ)*s.C) := by
  rw [F, s.p.f_eq, Real.rpow_sub s.Tpos, Real.rpow_add s.Tpos, Real.rpow_add s.Tpos,
    s.Kpow, s.Mpow, C]
  norm_num
theorem W_eq : s.W = max 1 (s.H₀ / s.R) := by
  rw [W, s.p.w_eq, (show Monotone (fun z : ℝ => s.T^z) from
    fun _ _ h => Real.rpow_le_rpow_of_exponent_le s.T1.le h).map_max]
  simp only [Real.rpow_zero, Real.rpow_sub s.Tpos, H₀, R]
theorem ρ_eq : s.ρ = min 1 (s.H₀ / s.R) := by
  rw [ρ, s.p.ρ_eq, (show Monotone (fun z : ℝ => s.T^z) from
    fun _ _ h => Real.rpow_le_rpow_of_exponent_le s.T1.le h).map_min]
  simp only [Real.rpow_zero, Real.rpow_sub s.Tpos, H₀, R]
end Frame
end RootSieve
