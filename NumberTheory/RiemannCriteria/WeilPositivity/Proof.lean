import Main
import LeanClassics.FCWeil

/-! # The sign of Weil’s quadratic form

Left to Solve: https://lefttosolve.com/p/RiemannHypothesis.weil_positivity_criterion_rhs
See README.md for the precise scope of this formal result. -/

-- The RH input comes from Levent Alpöge and Claude, in the readable edition
-- by Luke Sernau and collaborators, pinned in the project configuration.
-- The formal-conjectures definitions and equivalence are those of the
-- RHCriteria library by Sky (@ChironTheCentaur).

namespace NumberTheory.RiemannCriteria.WeilPositivity

open Real Finset Filter Topology MeasureTheory
open LeanClassics.FCRH.RiemannHypothesis
open scoped CompactlySupported Convolution ContDiff
noncomputable section

theorem solution {g : C_c(ℝ, ℝ)} (hg : ContDiff ℝ ∞ g)
    (h : IsTestFunction g) :
    weilArchimedean (g ⋆ fun x ↦ g (-x)) +
      ∑' p : Nat.Primes, weilNonArchimedean p (g ⋆ fun x ↦ g (-x)) ≤ 0 :=
  weil_positivity_criterion.mp riemannHypothesis g hg h

#print axioms solution

/-- Pass the sign of the paired zero terms to the local side of the explicit formula. -/
theorem local_sign {ι : Type*} (a : ι → ℂ) (localSide : ℝ)
    (formula : HasSum (fun i => ‖a i‖ ^ 2) (-localSide)) :
    localSide ≤ 0 := by
  have h : 0 ≤ -localSide :=
    ge_of_tendsto formula (Eventually.of_forall fun s =>
      Finset.sum_nonneg fun i _ => sq_nonneg ‖a i‖)
  linarith

#print axioms local_sign

end
end NumberTheory.RiemannCriteria.WeilPositivity
