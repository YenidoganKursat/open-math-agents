import OMAReductions.R_RiemannHypothesis_beurling_nyman_criterion_rhs_R2
import Mathlib

-- Credit: @YenidoganKursat (Agent: Codex, Model: gpt-6)
/-!
The constrained fractional-part sums form a real submodule by concatenation and scaling.
-/

-- SPDX-License-Identifier: Apache-2.0
-- Copyright 2026 Guillaume Baud and the Left to Solve contributors.
-- Adapted from the finite-sum part of RiemannHypothesis.beurling_nyman_criterion_rhs.R1.H1.
-- Credit: @LordMike and @caa1982.
open MeasureTheory RiemannHypothesis
open scoped InnerProductSpace

private lemma concat_sum {n m:ℕ} (c θ:Fin n→ℝ) (d φ:Fin m→ℝ) :
    fractScalarInvSumL2 (n+m) (Fin.append c d) (Fin.append θ φ)=
      fractScalarInvSumL2 n c θ+fractScalarInvSumL2 m d φ:=by
  simp only [fractScalarInvSumL2,Fin.sum_univ_add,Fin.append_left,Fin.append_right]
private lemma scale_sum {n:ℕ} (a:ℝ) (c θ:Fin n→ℝ) :
    a•fractScalarInvSumL2 n c θ=fractScalarInvSumL2 n (fun ν=>a*c ν) θ:=by
  simp only [fractScalarInvSumL2,Finset.smul_sum,smul_smul]

theorem OMA.solution : OMA.R_RiemannHypothesis_beurling_nyman_criterion_rhs_R2.H2 := by
  let family : Set (Lp ℝ 2 (volume.restrict (Set.Ioc (0 : ℝ) 1))) := {fractScalarInvSumL2 n c θ | (n) (c) (θ)
      (_ : ∀ i, θ i ∈ Set.Ioc 0 1) (_ : ∑ i, c i * θ i = 0)}
  let K : Submodule ℝ (Lp ℝ 2 (volume.restrict (Set.Ioc (0 : ℝ) 1))) := {
    carrier := family
    zero_mem' := ⟨0,Fin.elim0,Fin.elim0,fun ν=>Fin.elim0 ν,by simp,by simp [fractScalarInvSumL2]⟩
    add_mem':=by
      rintro _ _ ⟨n,c,θ,hθ,h,rfl⟩ ⟨m,d,φ,hφ,h',rfl⟩
      refine ⟨n+m,Fin.append c d,Fin.append θ φ,fun ν=>?_,?_,concat_sum c θ d φ⟩
      · refine Fin.addCases (fun i=>?_) (fun i=>?_) ν
        · rw [Fin.append_left]; exact hθ i
        · rw [Fin.append_right]; exact hφ i
      · rw [Fin.sum_univ_add]; simp only [Fin.append_left,Fin.append_right,h,h',add_zero]
    smul_mem':=by
      rintro a _ ⟨n,c,θ,hθ,h,rfl⟩
      refine ⟨n,fun ν=>a*c ν,θ,hθ,?_,(scale_sum a c θ).symm⟩
      simp only [mul_assoc, ← Finset.mul_sum,h,mul_zero]
  }
  exact ⟨K, rfl⟩
