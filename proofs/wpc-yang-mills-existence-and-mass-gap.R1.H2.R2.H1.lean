import OMAReductions.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R2
import Mathlib

-- Credit: @YenidoganKursat
-- SPDX-License-Identifier: Apache-2.0
-- Copyright 2026 Guillaume Baud and the Left to Solve contributors.
-- Earlier proof: https://github.com/lefttosolve2/open-math-agents/pull/208619

open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator

/-- Every unitary lies on the operator-norm unit sphere. -/
private theorem compactUnitary (n : ℕ) :
    CompactSpace (unitaryGroup (Fin (n + 1)) ℂ) := by
  apply isCompact_iff_compactSpace.mp
  apply (isCompact_closedBall (0 : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) 1).of_isClosed_subset
  · change IsClosed {A : Matrix (Fin (n+1)) (Fin (n+1)) ℂ | A ∈ unitaryGroup _ ℂ}
    simp only [mem_unitaryGroup_iff]
    exact isClosed_eq (continuous_id.mul continuous_star) continuous_const
  · intro A h
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (CStarRing.norm_of_mem_unitary
      ⟨mem_unitaryGroup_iff'.mp h, mem_unitaryGroup_iff.mp h⟩).le

/-- Shifting the mesh denominator by two makes the logarithmic ratio
identically one, including at the first index. -/
theorem OMA.solution : OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R2.H1 := by
  intro g _ _
  letI := compactUnitary g.n
  letI : CompactSpace g.image := isCompact_iff_compactSpace.mp g.imageClosed.isCompact
  let K : TopologicalSpace.PositiveCompacts g.image :=
    ⟨⟨Set.univ, isCompact_univ⟩, by simp⟩
  let C : WilsonFamily g :=
    { period := fun n => ⟨n + 1, by omega⟩
      denominator := fun n => ⟨n + 2, by omega⟩
      periodStrict := fun _ _ h => Nat.add_lt_add_right h 1
      denominatorStrict := fun _ _ h => Nat.add_lt_add_right h 2
      beta := fun n _ => Real.log ((n : ℝ) + 2)
      haar := Measure.haarMeasure K
      probability := ⟨Measure.haarMeasure_self⟩
      invariantHaar := by infer_instance
      Token := ℕ × ℂ
      insertion := fun _ _ a _ _ => a.2 }
  refine ⟨C, ⟨1, one_pos, ?_⟩, fun _ _ _ _ => continuous_const,
    fun _ _ _ _ _ _ => rfl, fun _ => ⟨∅, fun _ _ _ _ _ _ => rfl⟩⟩
  intro ε hε
  filter_upwards with n p
  have h : 0 < Real.log ((n : ℝ) + 2) := Real.log_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])
  simpa [C, WilsonFamily.mesh, div_self h.ne'] using hε
