import OMAReductions.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1_H3_R1_H2_R2_H2_R2
import Mathlib

-- Credit: @YenidoganKursat
/-!
# A half-disk estimate from the Cauchy integral formula

On the circle of radius r about z the kernel (u - z) / (u - w) has
norm at most two whenever the distance from w to z is less than r / 2.
Taking the average after the triangle inequality gives the same bound
for every such w, in terms of the average of the norm of f.
-/

open Real Metric

private theorem average_norm (f : ℂ → ℂ) (z : ℂ) (r : ℝ) :
    ‖circleAverage f z r‖ ≤ circleAverage (fun u => ‖f u‖) z r := by
  rw [circleAverage, circleAverage, norm_smul, Real.norm_of_nonneg (inv_pos.mpr two_pi_pos).le,
    smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (intervalIntegral.norm_integral_le_integral_norm
    two_pi_pos.le) (inv_pos.mpr two_pi_pos).le

set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1_H3_R1_H2_R2_H2_R2.H1 := by
  intro z r hr f hf w hw
  have hw' : dist w z < r/2 := mem_ball.mp hw
  have hw'' : w ∈ ball z |r| := by
    rw [abs_of_pos hr, mem_ball]; linarith
  have cont : DiffContOnCl ℂ f (ball z |r|) := by
    rw [abs_of_pos hr]
    exact ⟨hf.mono ball_subset_closedBall, hf.continuousOn.mono closure_ball_subset_closedBall⟩
  let g := fun u : ℂ => ((u-z)/(u-w)) • f u
  have dist_lower (u : ℂ) (hu : u ∈ sphere z r) : r/2 < ‖u-w‖ := by
    rw [← dist_eq_norm]
    linarith [dist_triangle u w z, mem_sphere.mp hu]
  have cf : ContinuousOn f (sphere z r) := hf.continuousOn.mono sphere_subset_closedBall
  have cg : ContinuousOn g (sphere z r) := by
    refine ((continuousOn_id.sub continuousOn_const).div
      (continuousOn_id.sub continuousOn_const) ?_).smul cf
    intro u hu
    exact norm_pos_iff.mp ((half_pos hr).trans (dist_lower u hu))
  have mono : circleAverage (fun u => ‖g u‖) z r ≤
      circleAverage (fun u => (2 : ℝ) • ‖f u‖) z r := by
    have c2 : ContinuousOn (fun _ : ℂ => (2 : ℝ)) (sphere z r) := continuousOn_const
    refine circleAverage_mono (f₂ := fun u => (2 : ℝ) • ‖f u‖)
      (cg.norm.circleIntegrable hr.le) ((c2.smul cf.norm).circleIntegrable hr.le) ?_
    rw [abs_of_pos hr]
    intro u hu
    dsimp only [g]
    rw [norm_smul, norm_div, ← dist_eq_norm u z, mem_sphere.mp hu, smul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    exact (div_le_iff₀ ((half_pos hr).trans (dist_lower u hu))).mpr (by linarith [dist_lower u hu])
  rw [circleAverage_fun_smul, smul_eq_mul] at mono
  have hvalue : circleAverage g z r = f w := cont.circleAverage_smul_div hw''
  rw [← hvalue]
  exact (average_norm g z r).trans mono
