module

public import NumberTheory.PrimitiveRoots.Density
public import FormalConjecturesProofs.ArtinPrimitiveRootsERHFC
import OAI.NumberTheory.ExtendedRiemannHypothesis.FormalConjectures

@[expose] public section

/-! # The number fields in Hooley's sieve

The analytic input is the OpenAI formalization of the extended Riemann
hypothesis for Dedekind zeta functions. The formulation of Hooley's
theorem is due to Skyler Niedzielski. The common dependency is the
Lean 4.36 port by @markprizmic1-source. See the package configuration for the
exact revision. This proof uses the two underlying libraries directly.
-/

namespace NumberTheory.PrimitiveRoots

open Polynomial ArtinPrimitiveRootsConjecture

/-- A single number field argument works for every integer base and
every squarefree sieve index, including the index one. -/
theorem kummer (a : ℤ) : HooleyHypothesis a := by
  intro k _
  let := NumberField.of_module_finite ℚ (X ^ k - C (a : ℚ)).SplittingField
  exact OAI.NumberTheory.ERH.extended_riemann_hypothesis _

#print axioms kummer

end NumberTheory.PrimitiveRoots
