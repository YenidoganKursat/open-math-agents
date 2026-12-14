import Main
import LeanClassics.FCNyman

/-! # The Mellin obstruction to Beurling–Nyman density

Left to Solve: https://lefttosolve.com/p/RiemannHypothesis.beurling_nyman_criterion_rhs
See README.md for the precise scope of this formal result. -/

-- The RH input comes from Levent Alpöge and Claude, in the readable edition
-- by Luke Sernau and collaborators, pinned in the project configuration.
-- The formal-conjectures definitions and equivalence are those of the
-- RHCriteria library by Sky (@ChironTheCentaur).

namespace NumberTheory.RiemannCriteria.BeurlingNyman

open Real Finset Filter Topology MeasureTheory
open LeanClassics.FCRH.RiemannHypothesis
open scoped CompactlySupported Convolution ContDiff
noncomputable section

theorem solution :
    Dense { fractScalarInvSumL2 n c θ | (n) (c) (θ)
      (_hθ : ∀ ν, θ ν ∈ Set.Ioc 0 1) (_h : ∑ ν, c ν * θ ν = 0) } :=
  beurling_nyman_criterion.mp riemannHypothesis

#print axioms solution

/-- A continuous scalar functional separating a point from a family obstructs density. -/
theorem obstruction {E : Type*} [TopologicalSpace E] (family : Set E) (f : E → ℂ)
    (hf : Continuous f) (zero : ∀ x ∈ family, f x = 0) (v : E) (hv : f v ≠ 0) :
    ¬ Dense family := by
  intro hd
  have hc : IsClosed {x | f x = 0} := isClosed_eq hf continuous_const
  exact hv (closure_minimal (s := family) (t := {x | f x = 0}) zero hc (hd v))

#print axioms obstruction

end
end NumberTheory.RiemannCriteria.BeurlingNyman
