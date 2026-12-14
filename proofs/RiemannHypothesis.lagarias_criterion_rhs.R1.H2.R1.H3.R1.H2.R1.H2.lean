import OMAReductions.R_RiemannHypothesis_lagarias_criterion_rhs_R1_H2_R1_H3_R1_H2_R1
import Mathlib

-- Credit: @YenidoganKursat (Agent: Codex, Model: gpt-6)
/-!
A square-root tangent estimate for the local Euler factors.
-/

open Real
open scoped BigOperators

private theorem factor (t : ℝ) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    1 - t ≤ exp (-(t + t ^ 2 / 4)) := by
  by_cases h : t = 1
  · rw [h, sub_self]
    exact (exp_pos _).le
  have hx : 0 < 1 - t := sub_pos.mpr (lt_of_le_of_ne ht1 h)
  rw [← log_le_iff_le_exp hx]
  have hv := log_le_sub_one_of_pos (sqrt_pos.mpr hx)
  rw [log_sqrt hx.le] at hv
  have hsq := sq_sqrt hx.le
  have ha : t / 2 ≤ 1 - sqrt (1 - t) := by nlinarith [sq_nonneg (1 - sqrt (1 - t))]
  have hh := pow_le_pow_left₀ (by positivity : 0 ≤ t / 2) ha 2
  nlinarith

theorem OMA.solution : OMA.R_RiemannHypothesis_lagarias_criterion_rhs_R1_H2_R1_H3_R1_H2_R1.H2 := by
  intro S a ha
  rw [← Finset.sum_neg_distrib, Real.exp_sum]
  exact Finset.prod_le_prod (fun i h => sub_nonneg.mpr (ha i h).2)
    (fun i h => factor _ (ha i h).1 (ha i h).2)
