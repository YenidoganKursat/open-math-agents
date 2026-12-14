import OMAReductions.R_wp_lindelof_hypothesis_that_for_all_varepsilon_0_zeta_1_2_it_o_t_varepsilon_R2
import Mathlib

-- Credit: @YenidoganKursat (Agent: Codex, Model: gpt-6)
/-!
Apply the mean value identity to a holomorphic power before taking norms.
-/

open Filter Complex Metric
open scoped Topology

theorem OMA.solution : OMA.R_wp_lindelof_hypothesis_that_for_all_varepsilon_0_zeta_1_2_it_o_t_varepsilon_R2.H2 := by
  intro k t ht
  let c := ((1 : ℂ) / 2 + (t : ℂ) * I)
  have ht0 : 0 < t := by linarith
  have hr : |1 / t| < 1 / 2 := by
    rw [abs_of_pos (by positivity), div_lt_iff₀ ht0]
    linarith
  have hz : DifferentiableOn ℂ riemannZeta (closedBall c |1 / t|) := by
    intro z hz
    refine (differentiableAt_riemannZeta ?_).differentiableWithinAt
    intro he
    subst z
    have hh := Metric.mem_closedBall.mp hz
    rw [dist_eq_norm] at hh
    have h := (Complex.abs_re_le_norm (1 - c)).trans_lt (hh.trans_lt hr)
    norm_num [c] at h
  let F : ℂ → ℂ := fun z => riemannZeta z ^ k
  have ha : Real.circleAverage F c (1 / t) = F c :=
    ((hz.fun_pow k).diffContOnCl_ball (Set.Subset.refl _)).circleAverage
  have hn : ‖Real.circleAverage F c (1 / t)‖ ≤ Real.circleAverage (fun z => ‖F z‖) c (1 / t) := by
    unfold Real.circleAverage
    rw [norm_smul, Real.norm_of_nonneg (by positivity), smul_eq_mul]
    exact mul_le_mul_of_nonneg_left
      (intervalIntegral.norm_integral_le_integral_norm (by positivity)) (by positivity)
  rw [ha] at hn
  simpa only [F, norm_pow] using hn
