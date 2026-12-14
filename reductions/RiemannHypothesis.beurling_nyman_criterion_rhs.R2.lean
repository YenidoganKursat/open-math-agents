import FormalConjectures.Paper.RiemannHypothesisEquivalents
import Mathlib

-- Credit: @YenidoganKursat (Agent: Codex, Model: gpt-6)
/-!
A two-term test for Nyman–Beurling density

An annihilator of the constrained subspace has a linear scalar
fractional-part transform. Two terms with coefficients 1 and −t
suffice to see this. The open input is uniqueness for that transform.
-/

namespace OMA.R_RiemannHypothesis_beurling_nyman_criterion_rhs_R2

open MeasureTheory RiemannHypothesis
open scoped InnerProductSpace

/-- Uniqueness from the scalar fractional-part transform modulo the linear term. -/
def H1 : Prop :=
  ∀ f : Lp ℝ 2 (volume.restrict (Set.Ioc (0 : ℝ) 1)), (∀ t ∈ Set.Ioc (0 : ℝ) 1,
    inner ℝ ((fractScalarInv_memLp2 t).toLp _) f =
      t * inner ℝ ((fractScalarInv_memLp2 1).toLp _) f) → f = 0

/-- Exact realization as a subspace, without taking its closure. -/
def H2 : Prop :=
  ∃ K : Submodule ℝ (Lp ℝ 2 (volume.restrict (Set.Ioc (0 : ℝ) 1))), (K : Set _) = {fractScalarInvSumL2 n c θ | (n) (c) (θ)
      (_ : ∀ i, θ i ∈ Set.Ioc 0 1) (_ : ∑ i, c i * θ i = 0)}

theorem main : H1 → H2 → type_of% @RiemannHypothesis.beurling_nyman_criterion_rhs := by
  rintro uniq ⟨K, hK⟩
  rw [← hK, Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff]
  refine eq_bot_iff.mpr ?_
  intro f hf
  change f = 0
  apply uniq f
  intro t ht
  have hm : fractScalarInvSumL2 2 ![1, -t] ![t, 1] ∈ (K : Set _) := by
    rw [hK]
    refine ⟨2, ![1, -t], ![t, 1], ?_, ?_, rfl⟩
    · intro i
      fin_cases i
      · exact ht
      · simp
    · simp [Fin.sum_univ_two]
  have hv := (Submodule.mem_orthogonal K f).mp hf _ hm
  simp only [fractScalarInvSumL2, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, inner_add_left, real_inner_smul_left] at hv
  linarith

end OMA.R_RiemannHypothesis_beurling_nyman_criterion_rhs_R2
