import SqrtBound.OffError
import SqrtBound.OffMain

/-!
# Uniform positive-difference block bound

The transform, amplitude theorem and mean estimate are used at their
original interfaces. On every frame the output is a fixed multiple
of MN² T^(-η/4), and this multiple is absorbed for each δ < η/4.
-/

noncomputable section
open Filter Finset
namespace RootSieve

namespace Off

theorem absorb {T η δ C : ℝ} (hT : 0 < T) (hc : C ≤ T^(η/4-δ)) (M N : ℕ) :
    C * ((M:ℝ)*N^2*T^(-(η/4))) ≤ (M:ℝ)*N^2*T^(-δ) := by
  refine (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ (M:ℝ)*N^2*T^(-(η/4)))).trans_eq ?_
  rw [mul_left_comm, ← Real.rpow_add hT, show η/4-δ + -(η/4) = -δ by ring]

end Off

theorem offBound_of_meanBound (hR : ReciprocalBound) (hA : AmplitudeBound) (hM : MeanBound) :
    OffBound := by
  intro ψ hψ η hη hη' δ _ hδ'
  obtain ⟨R, hR₁, htrans⟩ := hR ψ hψ
  obtain ⟨P, hP₁, hamp⟩ := hA ψ hψ
  let C := 2048 * P + 16 * R * (Off.logCost η + 20)
  have hs : 0 < η/4-δ := sub_pos.mpr hδ'
  filter_upwards [hM η hη hη' (η/4) (by positivity) (by linarith),
    (tendsto_rpow_atTop hs).eventually (eventually_ge_atTop C), eventually_ge_atTop 2]
    with T hmean hc ht
  have ht₁ : 1 < T := by linarith
  intro M N hm hn hm' hn' hH x hx₁ hx₂ D K hd hd' hk hk' A hgood I hi
  obtain ⟨p,hp,pm,pn,pd,pk⟩ := exps_exists ht₁ hη hη' hm hn hm' hn' hH hd hd' hk hk'
  let s : Frame := ⟨T,p,M,N,D,K,x,ht₁,pm,pn,pd,pk,hx₁,hx₂⟩
  have hηs : s.p.η = η := hp
  have hHs : s.H = ⌊height T η M N⌋₊ := by
    rw [Frame.H, s.H_eq, hηs]
  have hA' : s.Good A := hgood
  have hi' : I ⊆ Icc s.K (4*s.K) := hi
  have hlead : leadMean ψ s.M s.H s.x s.L A I ≤ 2048 * P * Off.scale s := by
    refine Off.lead_le s (zero_le_one.trans hP₁) hA' ?_ ?_
    · intro V hv hv'
      rw [s.L_eq] at hv' ⊢
      exact hamp s.M s.H s.x s.F A I V s.M1 s.xPos s.Fpos
        (fun u hu => (s.pos_triple (hA' u hu)).2.2.2)
        (fun k hki => s.K1.trans (mem_Icc.mp (hi' hki)).1) hv hv'
    · intro hv a ha
      rw [hηs]
      exact hmean s rfl hp hv A hA' I hi' a ha
  have herror := Off.error_le s ht (zero_le_one.trans hR₁) hA' hi'
  have hfull := Off.transform (ψ:=ψ) (R:=R) s hA' hi' (fun c k hc hk =>
    htrans s.M s.x c k s.F s.M1 s.xPos hc hk s.F1)
  have hfin := hfull.trans (add_le_add hlead herror)
  rw [← add_mul, Off.scale, hηs] at hfin
  rw [← hHs]
  exact hfin.trans (Off.absorb s.Tpos hc M N)

end RootSieve
