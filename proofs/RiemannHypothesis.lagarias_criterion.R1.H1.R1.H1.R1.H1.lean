import OMAReductions.R_RiemannHypothesis_lagarias_criterion_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @YenidoganKursat (Agent: Codex, Model: gpt-6)
/-!
Termwise comparison of the two finite geometric sums followed by multiplicativity.
-/

open Real
open scoped ArithmeticFunction.sigma

theorem OMA.solution : OMA.R_RiemannHypothesis_lagarias_criterion_R1_H1_R1_H1_R1.H1 := by
  intro p q k r hp hq hpq hpr hqr
  have h : σ 1 (q ^ k) * p ^ k ≤ σ 1 (p ^ k) * q ^ k := by
    rw [ArithmeticFunction.sigma_one_apply_prime_pow hq,
      ArithmeticFunction.sigma_one_apply_prime_pow hp, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_le_sum ?_
    intro i hi
    have hle : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    calc
      q ^ i * p ^ k = q ^ i * p ^ i * p ^ (k - i) := by
        rw [mul_assoc, ← pow_add, Nat.add_sub_of_le hle]
      _ ≤ q ^ i * p ^ i * q ^ (k - i) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hpq.le _)
      _ = p ^ i * q ^ k := by
        rw [Nat.mul_comm (q ^ i), mul_assoc, ← pow_add, Nat.add_sub_of_le hle]
  rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (hqr.pow_left k),
      ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (hpr.pow_left k)]
  convert Nat.mul_le_mul_right (σ 1 r * r) h using 1 <;> ring
