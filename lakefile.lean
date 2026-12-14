import Lake
open Lake DSL

package MathematicalProofs where
  leanOptions := #[⟨`autoImplicit, false⟩]

require Zeta23 from git
  "https://github.com/anthropics/formal-math.git" @
  "6bb031d7ecd6f25331359cd20e5d4333f389da9b" / "zeta23"

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "v4.33.0"

@[default_target] lean_lib NumberTheory where
  globs := #[.submodules `NumberTheory.ZetaAndLFunctions.SimpleZeros]
