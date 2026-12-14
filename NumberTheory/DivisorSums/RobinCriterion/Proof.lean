import FCRobinLagarias.Robin

/-! # Robin’s criterion at the cutoff

Left to Solve: https://lefttosolve.com/p/RiemannHypothesis.robin_criterion
See README.md for the precise scope of this formal result. -/

-- Robin1984 by @kimihiro64, ported to Lean 4.35 by Sky (@ChironTheCentaur).
-- The strict Lagarias criterion also uses the finite certificates in that port.

namespace NumberTheory.DivisorSums.RobinCriterion

open Real Finset Filter Topology MeasureTheory
open scoped ArithmeticFunction.sigma
noncomputable section

theorem solution :
    RiemannHypothesis ↔ ∀ n : ℕ, 5040 < n →
      (σ 1 n : ℝ) < exp eulerMascheroniConstant * n * log (log n) :=
  LeanClassics.FCRH.RiemannHypothesis.robin_criterion

#print axioms solution

/-- Failure of a strict universal bound produces a first counterexample. -/
theorem first_failure (s b : ℕ → ℝ)
    (h : ¬ ∀ n, 5040 < n → s n < b n) :
    ∃ n, 5041 ≤ n ∧ b n ≤ s n ∧ ∀ m, 5040 < m → m < n → s m < b m := by
  classical
  have he : ∃ n, 5040 < n ∧ b n ≤ s n := by
    by_contra! hall
    exact h hall
  obtain ⟨hn, hs⟩ := Nat.find_spec he
  refine ⟨Nat.find he, hn, hs, fun m hm hmn => ?_⟩
  exact lt_of_not_ge fun hge => Nat.find_min he hmn ⟨hm, hge⟩

#print axioms first_failure

end
end NumberTheory.DivisorSums.RobinCriterion
