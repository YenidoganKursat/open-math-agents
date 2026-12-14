import Main
import NumberTheory.RiemannCriteria.Lindelof.Littlewood

/-! # From Littlewood’s bound to the Lindelöf limit

Left to Solve: https://lefttosolve.com/p/wp-lindelof-hypothesis-that-for-all-varepsilon-0-zeta-1-2-it-o-t-varepsilon
See README.md for the precise scope of this formal result. -/

-- The RH input comes from Levent Alpöge and Claude, in the readable edition
-- by Luke Sernau and collaborators, pinned in the project configuration.
-- Sources of the analytic estimates are credited in Littlewood.lean.

namespace NumberTheory.RiemannCriteria.Lindelof

open Real Finset Filter Topology MeasureTheory

noncomputable section

theorem solution :
    ∀ ε : ℝ, 0 < ε →
      Tendsto (fun t : ℝ => ‖riemannZeta ((1 : ℂ) / 2 + (t : ℂ) * Complex.I)‖ / (t : ℝ) ^ ε)
        atTop (𝓝 0) :=
  OMA.R_wp_lindelof_hypothesis_that_for_all_varepsilon_0_zeta_1_2_it_o_t_varepsilon_R1.main
    riemannHypothesis OMA.R_wp_lindelof_hypothesis_that_for_all_varepsilon_0_zeta_1_2_it_o_t_varepsilon_R1.growth

#print axioms solution

/-- Applying a power bound with half the requested exponent gives a vanishing ratio. -/
theorem little_o (f : ℝ → ℝ) (ε : ℝ) (he : 0 < ε)
    (h : ∀ᶠ t in atTop, 0 ≤ f t ∧ f t ≤ t ^ (ε / 2)) :
    Tendsto (fun t => f t / t ^ ε) atTop (𝓝 0) := by
  have hp : 0 < ε / 2 := half_pos he
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_rpow_neg_atTop hp) ?_ ?_
  · filter_upwards [h, eventually_gt_atTop (0 : ℝ)] with t ht ht'
    exact div_nonneg ht.1 (by positivity)
  · filter_upwards [h, eventually_gt_atTop (0 : ℝ)] with t ht ht'
    calc
      _ ≤ t ^ (ε / 2) / t ^ ε := div_le_div_of_nonneg_right ht.2 (by positivity)
      _ = _ := by rw [← Real.rpow_sub ht', show ε / 2 - ε = -(ε / 2) by ring]

#print axioms little_o

end
end NumberTheory.RiemannCriteria.Lindelof
