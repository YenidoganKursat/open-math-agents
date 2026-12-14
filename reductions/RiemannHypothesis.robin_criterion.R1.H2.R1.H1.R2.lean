import OMAReductions.R_RiemannHypothesis_robin_criterion_R1_H2_R1
import Mathlib

-- Credit: @YenidoganKursat (Agent: Codex, Model: gpt-6)
/-!
A discrete lcm criterion for the quantitative prime number theorem

The open input involves only log lcm(1,…,n) at integers. The second
step controls the entire prime-power and rounding cost. Comparing
x with floor(x)² then costs a factor of at most four.
-/

namespace OMA.R_RiemannHypothesis_robin_criterion_R1_H2_R1_H1_R2

open Chebyshev Real

/-- Purely discrete estimate for the size of the least common multiple. -/
def H1 : Prop := ∃ A : ℝ, 0 ≤ A ∧ ∀ n : ℕ, 2 ≤ n →
    |log (Nat.lcmUpto n) - n| * log (n : ℝ) ^ 2 ≤ A * n

/-- Uniform cost of removing prime powers and the floor. -/
def H2 : Prop := ∃ B : ℝ, 0 ≤ B ∧ ∀ x : ℝ, 2 ≤ x →
    (|log (Nat.lcmUpto ⌊x⌋₊) - theta x| + 1) * log x ^ 2 ≤ B * x

theorem main : H1 → H2 → OMA.R_RiemannHypothesis_robin_criterion_R1_H2_R1.H1 := by
  rintro ⟨A, ha, h⟩ ⟨B, hb, hB⟩
  refine ⟨4 * A + B, by positivity, ?_⟩
  intro x hx
  let n := ⌊x⌋₊
  have hn : 2 ≤ n := Nat.le_floor (by norm_num; exact hx)
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by positivity
  have hn1 : (n : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hn2 : x < (n : ℝ) + 1 := Nat.lt_floor_add_one x
  have hl : 0 < log x := log_pos (by linarith)
  have hg : log x ≤ 2 * log (n : ℝ) := by
    have ht : x ≤ (n : ℝ) ^ 2 := by nlinarith
    simpa only [log_pow, Nat.cast_ofNat] using log_le_log (by linarith) ht
  let y := log (Nat.lcmUpto n)
  have hp : |theta x - x| ≤ |y - (n : ℝ)| + (|y - theta x| + 1) := by
    rw [abs_le]
    constructor <;> linarith [le_abs_self (y - (n : ℝ)), neg_le_abs (y - (n : ℝ)),
      le_abs_self (y - theta x), neg_le_abs (y - theta x)]
  apply (le_div_iff₀ (pow_pos hl 2)).mpr
  refine (mul_le_mul_of_nonneg_right hp (sq_nonneg _)).trans ?_
  rw [add_mul, add_mul (4 * A) B]
  refine add_le_add ?_ (hB x hx)
  calc
    _ ≤ |y - (n : ℝ)| * (2 * log (n : ℝ)) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl.le hg _) (abs_nonneg _)
    _ = 4 * (|y - (n : ℝ)| * log (n : ℝ) ^ 2) := by ring
    _ ≤ 4 * (A * x) := mul_le_mul_of_nonneg_left
      ((h n hn).trans (mul_le_mul_of_nonneg_left hn1 ha)) (by norm_num)
    _ = _ := by ring

end OMA.R_RiemannHypothesis_robin_criterion_R1_H2_R1_H1_R2
