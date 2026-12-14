import Lake
open Lake DSL

package DivisorSums where
  packagesDir := "../../.lake/lean435"
  leanOptions := #[⟨`autoImplicit, false⟩]

require GRH from git
  "https://github.com/leanprover-community/riemann-hypothesis" @
  "1053c8dddfb0a168e8a60ac437d06f665fd012df" / "grh"

require RobinLagarias from git
  "https://github.com/ChironTheCentaur/rh-lab-robin-lagarias.git" @
  "1881f459eb0c113a45835a34c837b74361fd0b35"

require mathlib from git
  "https://github.com/leanprover-community/mathlib4" @
  "56a005855ea17e0b0958f73ec801ae140b0a1679"

@[default_target] lean_lib NumberTheory where
  srcDir := "../.."
  globs := #[.submodules `NumberTheory.DivisorSums.RobinInequality,
    .submodules `NumberTheory.DivisorSums.LagariasInequality,
    .submodules `NumberTheory.DivisorSums.LagariasCriterion,
    .submodules `NumberTheory.DivisorSums.RobinCriterion,
    .submodules `NumberTheory.DivisorSums.TotientCriterion]
