import Main
import NumberTheory.DivisorSums.RobinCriterion.Proof

/-! # Robin’s strict divisor-sum inequality

Left to Solve: https://lefttosolve.com/p/RiemannHypothesis.robin_criterion_rhs
See README.md for the precise scope of this formal result. -/

-- The RH input comes from Levent Alpöge and Claude, in the readable edition
-- by Luke Sernau and collaborators, pinned in the project configuration.
-- Robin1984 by @kimihiro64, ported to Lean 4.35 by Sky (@ChironTheCentaur).
-- The strict Lagarias criterion also uses the finite certificates in that port.

namespace NumberTheory.DivisorSums.RobinInequality

open Real Finset Filter Topology MeasureTheory
open scoped ArithmeticFunction.sigma
noncomputable section

theorem solution :
    ∀ n : ℕ, 5040 < n →
      (σ 1 n : ℝ) < exp eulerMascheroniConstant * n * log (log n) :=
  RobinCriterion.solution.mp riemannHypothesis

#print axioms solution

/-- Convert a normalized inequality to Robin's strict bound, retaining the cutoff. -/
theorem normalized_iff (n : ℕ) (hn : 5040 < n) (a γ : ℝ) :
    a / (n * log (log n)) < exp γ ↔ a < exp γ * n * log (log n) := by
  have h : (3 : ℝ) < n := by exact_mod_cast (show 3 < n by omega)
  have he : exp 1 < (n : ℝ) := by linarith [Real.exp_one_lt_d9]
  have hp : 1 < log (n : ℝ) := (lt_log_iff_exp_lt (by linarith)).mpr he
  rw [div_lt_iff₀ (mul_pos (by linarith : 0 < (n : ℝ)) (log_pos hp)), mul_assoc]

#print axioms normalized_iff

end
end NumberTheory.DivisorSums.RobinInequality
