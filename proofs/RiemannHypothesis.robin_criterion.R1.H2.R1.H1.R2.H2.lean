import OMAReductions.R_RiemannHypothesis_robin_criterion_R1_H2_R1_H1_R2
import Mathlib

-- Credit: @YenidoganKursat (Agent: Codex, Model: gpt-6)
/-!
An explicit logarithmic envelope absorbs the Chebyshev prime-power error.
-/

open Chebyshev Real

theorem OMA.solution : OMA.R_RiemannHypothesis_robin_criterion_R1_H2_R1_H1_R2.H2 := by
  obtain ⟨C, hC⟩ := psi_sub_theta_le_mul_sqrt
  refine ⟨16 * (|C| + 1), by positivity, ?_⟩
  intro x hx
  have hx0 : 0 < x := by linarith
  have hw : 1 ≤ sqrt x := Real.one_le_sqrt.mpr (by linarith)
  have hl : log x ≤ 4 * sqrt (sqrt x) := by
    have ht := log_le_sub_one_of_pos (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hx0))
    rw [log_sqrt (by positivity), log_sqrt hx0.le] at ht
    linarith
  have h2 : log x ^ 2 ≤ 16 * sqrt x := by
    have ht := pow_le_pow_left₀ (log_nonneg (by linarith : 1 ≤ x)) hl 2
    rw [mul_pow, sq_sqrt (by positivity)] at ht
    norm_num at ht
    exact ht
  rw [← psi_eq_log_lcmUpto, ← psi_eq_psi_coe_floor, abs_of_nonneg (sub_nonneg.mpr (theta_le_psi x))]
  have h1 : psi x - theta x + 1 ≤ (|C| + 1) * sqrt x := by
    rw [add_mul, one_mul]
    exact add_le_add ((hC x).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))) hw
  refine (mul_le_mul h1 h2 (sq_nonneg _) (by positivity)).trans_eq ?_
  calc
    _ = 16 * (|C| + 1) * (sqrt x * sqrt x) := by ring
    _ = _ := by rw [Real.mul_self_sqrt hx0.le]
