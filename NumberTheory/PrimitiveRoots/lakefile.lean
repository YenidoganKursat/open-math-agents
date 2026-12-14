import Lake
open Lake DSL

package PrimitiveRoots where
  leanOptions := #[⟨`autoImplicit, false⟩]

require Artin from git
  "https://github.com/markprizmic1-source/artin-lean.git" @
  "2d3fe54851211576235cba6c82e85b45a2ba8dda"

require mathlib from git
  "https://github.com/leanprover-community/mathlib4" @ "v4.36.0"

@[default_target] lean_lib NumberTheory where
  srcDir := "../.."
  globs := #[.one `NumberTheory.PrimitiveRoots.CombinedSieve,
    .one `NumberTheory.PrimitiveRoots.CyclotomicSplitting,
    .one `NumberTheory.PrimitiveRoots.Density,
    .one `NumberTheory.PrimitiveRoots.GaloisCount,
    .one `NumberTheory.PrimitiveRoots.HalfCount,
    .one `NumberTheory.PrimitiveRoots.Kummer,
    .one `NumberTheory.PrimitiveRoots.PrimeWeights,
    .one `NumberTheory.PrimitiveRoots.ProgressionSieve,
    .one `NumberTheory.PrimitiveRoots.Radicals,
    .one `NumberTheory.PrimitiveRoots.RationalDensity,
    .one `NumberTheory.PrimitiveRoots.RationalSplitting,
    .one `NumberTheory.PrimitiveRoots.SplittingLimit,
    .submodules `NumberTheory.PrimitiveRoots.ArtinConstant,
    .submodules `NumberTheory.PrimitiveRoots.NegativeIntegers,
    .submodules `NumberTheory.PrimitiveRoots.NegativeNineHalves,
    .submodules `NumberTheory.PrimitiveRoots.NegativeSevenHalves,
    .submodules `NumberTheory.PrimitiveRoots.NineHalves,
    .submodules `NumberTheory.PrimitiveRoots.OddPowers,
    .submodules `NumberTheory.PrimitiveRoots.PositiveDensity,
    .submodules `NumberTheory.PrimitiveRoots.Progressions,
    .submodules `NumberTheory.PrimitiveRoots.QuadraticCorrection]
