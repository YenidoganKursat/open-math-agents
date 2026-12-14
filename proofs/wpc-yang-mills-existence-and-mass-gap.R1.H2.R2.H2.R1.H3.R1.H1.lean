import OMAReductions.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R2_H2_R1_H3_R1
import Mathlib

-- Credit: @YenidoganKursat
/-!
Replace each coefficient by its value at the origin times a homogeneous
power of the total displacement. This keeps all reconstruction data as
well as the original channels and actors. At degree zero the frozen
coefficient is unchanged. The estimate uses no separation condition.
The remainder is a separate obligation in the parent reduction.
-/

open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open Filter Set
open scoped Topology

theorem OMA.solution : OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R2_H2_R1_H3_R1.H1 := by
  intro g _ _ h
  obtain ⟨C, reg, order, mono, T, conv, recT⟩ := h
  let U : Hierarchy C := { T with
    coefficient := fun a j i x o =>
      ((∑ k, ‖x k - o‖) ^ j) • T.coefficient a j i (fun _ => 0) 0 }
  have recU : U.Reconstructed :=
    ⟨recT.wightman, recT.faithful, recT.injective, recT.acts, recT.covers,
      recT.represents, recT.normalized, recT.fullSupport, recT.permutation,
      recT.smooth, recT.characterContinuity, recT.mixture, recT.analytic,
      recT.root, recT.boundary⟩
  refine ⟨C, reg, order, mono, U, conv, recU, ?_⟩
  intro I inst a M η ε hM _ hε j i
  let B := T.coefficient a j i (fun _ => 0) 0
  let K := (Fintype.card I : ℝ) * M
  have hw : 0 ≤ U.weight a := by unfold Hierarchy.weight; positivity
  have hneg : -U.weight a - ε < 0 := by linarith
  filter_upwards [(tendsto_rpow_neg_nhdsGT_zero hneg).eventually_ge_atTop
    (K ^ j * ‖B‖), self_mem_nhdsWithin] with r hr hr0
  have hp : 0 < r := hr0
  intro x o hx
  have hsum : (∑ k, ‖x k - o‖) ≤ K * r := by
    calc
      _ ≤ ∑ _k : I, M * r := Finset.sum_le_sum fun k _ => hx.1 k
      _ = K * r := by simp [K, mul_assoc]
  change ‖((∑ k, ‖x k - o‖) ^ j) • B‖ ≤ _
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  calc
    _ ≤ (K * r) ^ j * ‖B‖ := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) hsum j) (norm_nonneg _)
    _ = r ^ j * (K ^ j * ‖B‖) := by ring
    _ ≤ r ^ j * r ^ (-U.weight a - ε) := mul_le_mul_of_nonneg_left hr (by positivity)
    _ = _ := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hp]
      congr 1
      ring
