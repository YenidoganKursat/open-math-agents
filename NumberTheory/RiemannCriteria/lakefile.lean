import Lake
open Lake DSL

package RiemannCriteria where
  packagesDir := "../../.lake/lean435"
  leanOptions := #[⟨`autoImplicit, false⟩]

require GRH from git
  "https://github.com/leanprover-community/riemann-hypothesis" @
  "1053c8dddfb0a168e8a60ac437d06f665fd012df" / "grh"

require RHCriteria from git
  "https://github.com/ChironTheCentaur/rh-lab-rh-criteria.git" @
  "37fb82b9d0efddf855fe444f36efd77cfca9e76f"

require mathlib from git
  "https://github.com/leanprover-community/mathlib4" @
  "56a005855ea17e0b0958f73ec801ae140b0a1679"

@[default_target] lean_lib NumberTheory where
  srcDir := "../.."
  globs := #[.submodules `NumberTheory.RiemannCriteria.LiPositivity,
    .submodules `NumberTheory.RiemannCriteria.Lindelof,
    .submodules `NumberTheory.RiemannCriteria.WeilPositivity,
    .submodules `NumberTheory.RiemannCriteria.BeurlingNyman]
