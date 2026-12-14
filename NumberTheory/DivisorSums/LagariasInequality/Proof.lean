import Main
import NumberTheory.DivisorSums.LagariasCriterion.Proof

/-! # The harmonic-number bound for divisor sums

Left to Solve: https://lefttosolve.com/p/RiemannHypothesis.lagarias_criterion_rhs
See README.md for the precise scope of this formal result. -/

-- The RH input comes from Levent Alpöge and Claude, in the readable edition
-- by Luke Sernau and collaborators, pinned in the project configuration.
-- Robin1984 by @kimihiro64, ported to Lean 4.35 by Sky (@ChironTheCentaur).
-- The strict Lagarias criterion also uses the finite certificates in that port.

namespace NumberTheory.DivisorSums.LagariasInequality

open Real Finset Filter Topology MeasureTheory
open scoped ArithmeticFunction.sigma
noncomputable section

theorem solution :
    ∀ n : ℕ, 1 < n →
      (σ 1 n : ℝ) < harmonic n + exp (harmonic n) * log (harmonic n) :=
  LagariasCriterion.solution.mp riemannHypothesis

#print axioms solution

/-- The large-index comparison assuming the harmonic and Robin bounds. -/
theorem compare_bounds (s x h γ : ℝ) (hx : 1 < x) (hg : 0 ≤ γ)
    (hh : x + γ ≤ h) (hs : s < exp γ * exp x * log x) :
    s < h + exp h * log h := by
  have hp : 0 < x := by linarith
  have he : exp γ * exp x ≤ exp h := by rw [← exp_add]; exact exp_le_exp.mpr (by linarith)
  have hl := log_le_log hp (show x ≤ h by linarith)
  have hmul := mul_le_mul he hl (log_pos hx).le (exp_pos h).le
  linarith

#print axioms compare_bounds

end
end NumberTheory.DivisorSums.LagariasInequality
