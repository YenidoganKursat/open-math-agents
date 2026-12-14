import FCRobinLagarias.Lagarias

/-! # Lagarias’ criterion and the equality case

Left to Solve: https://lefttosolve.com/p/RiemannHypothesis.lagarias_criterion
See README.md for the precise scope of this formal result. -/

-- Robin1984 by @kimihiro64, ported to Lean 4.35 by Sky (@ChironTheCentaur).
-- The strict Lagarias criterion also uses the finite certificates in that port.

namespace NumberTheory.DivisorSums.LagariasCriterion

open Real Finset Filter Topology MeasureTheory
open scoped ArithmeticFunction.sigma
noncomputable section

theorem solution :
    RiemannHypothesis ↔ ∀ n : ℕ, 1 < n →
      (σ 1 n : ℝ) < harmonic n + exp (harmonic n) * log (harmonic n) :=
  LeanClassics.FCRH.RiemannHypothesis.lagarias_criterion

#print axioms solution

/-- Convert the equality-at-one convention to a strict statement above one. -/
theorem cutoff (a b : ℕ → ℝ) (first : a 1 = b 1) :
    (∀ n, 1 ≤ n → a n ≤ b n ∧ (a n = b n ↔ n = 1)) ↔
    (∀ n, 1 < n → a n < b n) := by
  constructor
  · intro h n hn
    obtain ⟨hle, he⟩ := h n hn.le
    exact lt_of_le_of_ne hle (fun e => hn.ne (he.mp e).symm)
  · intro h n hn
    by_cases he : n = 1
    · subst n
      simp [first]
    · have hl := h n (by omega)
      exact ⟨hl.le, iff_of_false hl.ne he⟩

#print axioms cutoff

end
end NumberTheory.DivisorSums.LagariasCriterion
