import SqrtBound.VDGeometry

/-! Uniform endpoint and logarithmic errors for the reciprocal transform. -/
noncomputable section
namespace RootSieve.VD
variable {M F Y : ℝ}

private lemma edge_left (d : Data M F Y) :
    edge M F (grad Y (leftEnd M Y)) ≤ M / F := by
  have hm := d.mp
  have hf := d.fp
  have hy := d.yp
  rw [grad_left hy hm]
  refine (edge_snap (by positivity) M F).trans ?_
  rw [div_le_div_iff₀ (by positivity) hf]
  calc
    _ ≤ M*(64*((M*F/8)/M^2)) := by field_simp; norm_num
    _ ≤ _ := by gcongr; exact d.lo

private lemma edge_right (d : Data M F Y) :
    edge M F (grad Y (rightEnd M Y)) ≤ 512 * (M/F) := by
  have hm := d.mp
  have hf := d.fp
  have hy := d.yp
  rw [grad_right hy hm]
  refine (edge_snap (by positivity) M F).trans ?_
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) hf]
  calc
    _ = 512*M*(((M*F/8)/M^2)/16) := by field_simp; ring
    _ ≤ _ := by gcongr; exact d.lo

private lemma log_error (d : Data M F Y) :
    Real.log (grad Y (rightEnd M Y) - grad Y (leftEnd M Y) + 2) ≤
      2048 + Real.log (2+F) := by
  have hm := d.mp
  have hf := d.fp
  have hy := d.yp
  have s := end_span hy hm
  have hpos := grad_lt hy (s.ap hm) (s.ab hm)
  have hneg := grad_neg hy (s.bp hm)
  have hup : -grad Y (leftEnd M Y) ≤ 2048 * F := by
    rw [grad_left hy hm, neg_neg]
    refine (snap_bounds (by positivity)).2.trans ?_
    calc
      _ ≤ 64*((32*M*F)/M^2) := by gcongr; exact d.hi
      _ = 2048*F/M := by field_simp; ring
      _ ≤ _ := div_le_self (by positivity) d.m
  calc
    _ ≤ Real.log (2048*(2+F)) := Real.log_le_log (by linarith) (by linarith)
    _ = Real.log 2048 + Real.log (2+F) := Real.log_mul (by norm_num) (by positivity)
    _ ≤ _ := add_le_add_left (Real.log_le_self (by norm_num)) _

lemma error_le (d : Data M F Y) :
    error M F (grad Y (leftEnd M Y)) (grad Y (rightEnd M Y)) ≤
    3000 * bError M F := by
  have hm := d.mp
  have hf := d.fp
  have hl : 0 ≤ Real.log (2+F) := Real.log_nonneg (by linarith)
  unfold error bError
  linarith [edge_left d, edge_right d, log_error d,
    show 0 ≤ M/F by positivity, show 0 ≤ F/M^2 by positivity]

end RootSieve.VD
