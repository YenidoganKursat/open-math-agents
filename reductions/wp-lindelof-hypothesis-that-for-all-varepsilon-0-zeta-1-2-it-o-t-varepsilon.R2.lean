import OMAStatements.S_wp_lindelof_hypothesis_that_for_all_varepsilon_0_zeta_1_2_it_o_t_varepsilon
import Mathlib

-- Credit: @YenidoganKursat (Agent: Codex, Model: gpt-6)
/-!
Shrinking-circle moments for Lindelöf

An absolute moment bound of order t² suffices if the exponent is
independent of the moment order k. The radius 1/t avoids the pole
at every height t ≥ 4. The companion proof verifies the submean
inequality directly from the analytic mean value theorem.
-/

namespace OMA.R_wp_lindelof_hypothesis_that_for_all_varepsilon_0_zeta_1_2_it_o_t_varepsilon_R2

open Filter Complex Metric
open scoped Topology

/-- A single polynomial envelope for every fixed absolute moment. -/
def H1 : Prop := ∀ k : ℕ, 0 < k → ∀ᶠ t : ℝ in atTop,
    Real.circleAverage (fun z => ‖riemannZeta z‖ ^ k)
      ((1 : ℂ) / 2 + (t : ℂ) * I) (1 / t) ≤ t ^ 2

/-- Submean inequality for powers on the shrinking circles. -/
def H2 : Prop := ∀ k : ℕ, ∀ t : ℝ, 4 ≤ t →
    ‖riemannZeta ((1 : ℂ) / 2 + (t : ℂ) * I)‖ ^ k ≤ Real.circleAverage (fun z => ‖riemannZeta z‖ ^ k)
      ((1 : ℂ) / 2 + (t : ℂ) * I) (1 / t)

theorem main : H1 → H2 → type_of% @OMA.S_wp_lindelof_hypothesis_that_for_all_varepsilon_0_zeta_1_2_it_o_t_varepsilon.main := by
  intro moments mean ε he
  obtain ⟨k, hk⟩ := exists_nat_gt (2 / ε)
  have kp : 0 < (k : ℝ) := (by positivity : (0 : ℝ) < 2 / ε).trans hk
  have k0 : 0 < k := by exact_mod_cast kp
  have small : 0 < ε - 2 / (k : ℝ) := by
    rw [sub_pos, div_lt_iff₀ kp, mul_comm]
    exact (div_lt_iff₀ he).mp hk
  refine squeeze_zero' ?_ ?_ (tendsto_rpow_neg_atTop small)
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    have : 0 < t := by linarith
    positivity
  filter_upwards [moments k k0, eventually_ge_atTop (4 : ℝ)] with t h ht
  have ht0 : 0 < t := by linarith
  rw [neg_sub, Real.rpow_sub ht0]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) k0.ne').mp
  rw [← Real.rpow_mul_natCast ht0.le, div_mul_cancel₀ _ kp.ne', Real.rpow_two]
  exact (mean k t ht).trans h

end OMA.R_wp_lindelof_hypothesis_that_for_all_varepsilon_0_zeta_1_2_it_o_t_varepsilon_R2
