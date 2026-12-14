import OMAReductions.R_RiemannHypothesis_lagarias_criterion_rhs_R1_H2_R1_H3_R1
import Mathlib

-- Credit: @YenidoganKursat (Agent: Codex, Model: gpt-6)
/-!
A quadratic prime-power correction to the Mertens estimate

Write t = p^(-1-v_p(m)). The companion inequality retains a quadratic
term in the exponential correction, uniformly even at t = 1. The analytic
input is now a bound for the uncorrected Mertens product with an explicit
additive allowance in the exponent. The arithmetic hypotheses are unchanged.
-/

namespace OMA.R_RiemannHypothesis_lagarias_criterion_rhs_R1_H2_R1_H3_R1_H2_R1

open Real
open scoped BigOperators

def H1 : Prop :=
  RiemannHypothesis →
    ∀ m P : ℕ, 5040 < m → P.Prime → 7 ≤ P → m.primeFactors = Nat.primesLE P →
      ∀ e : ℝ, 0 < e → e ≤ (1 : ℝ) / 28 →
        (∀ p ∈ Nat.primesLE P,
          1 ≤ m.factorization p ∧
          ((p : ℝ) ^ (m.factorization p + 2) - 1) / ((p : ℝ) ^ (m.factorization p + 1) - 1) ≤
            (p : ℝ) ^ (1 + e) ∧
          (p : ℝ) ^ (1 + e) ≤
            ((p : ℝ) ^ (m.factorization p + 1) - 1) / ((p : ℝ) ^ (m.factorization p) - 1)) →
        (∀ q : ℕ, q.Prime → P < q → 1 + 1 / (q : ℝ) ≤ (q : ℝ) ^ e) →
        (∏ p ∈ Nat.primesLE P, ((p : ℝ) / ((p : ℝ) - 1))) <
          exp eulerMascheroniConstant *
            Real.log (∑ p ∈ Nat.primesLE P, (m.factorization p : ℝ) * Real.log (p : ℝ)) *
            exp (∑ p ∈ Nat.primesLE P,
              let t := ((p : ℝ) ^ (m.factorization p + 1))⁻¹
              t + t ^ 2 / 4)

/-- A quadratic saving over the first-order exponential bound. -/
def H2 : Prop :=
  ∀ (S : Finset ℕ) (a : ℕ → ℝ), (∀ i ∈ S, 0 ≤ a i ∧ a i ≤ 1) →
    (∏ i ∈ S, (1 - a i)) ≤ exp (-(∑ i ∈ S, (a i + a i ^ 2 / 4)))

theorem main : H1 → H2 → OMA.R_RiemannHypothesis_lagarias_criterion_rhs_R1_H2_R1_H3_R1.H2 := by
  intro estimate penalty hr m P hm hp h7 heq e he hb hl hu
  let S := Nat.primesLE P
  let a := fun p : ℕ => ((p : ℝ) ^ (m.factorization p + 1))⁻¹
  let A := ∏ p ∈ S, ((p : ℝ) / ((p : ℝ) - 1))
  let B := exp eulerMascheroniConstant *
    log (∑ p ∈ S, (m.factorization p : ℝ) * log (p : ℝ))
  let D := ∑ p ∈ S, (a p + a p ^ 2 / 4)
  have hpp (p : ℕ) (h : p ∈ S) : 1 < (p : ℝ) := by
    exact_mod_cast (Nat.mem_primesLE.mp h).2.one_lt
  have hA : 0 ≤ A := Finset.prod_nonneg fun p h =>
    div_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (hpp p h).le)
  have hpen : (∏ p ∈ S, (1 - a p)) ≤ exp (-D) := by
    apply penalty
    intro i hi
    exact ⟨inv_nonneg.mpr (by positivity), inv_le_one_of_one_le₀ (one_le_pow₀ (hpp i hi).le)⟩
  have hest : A < B * exp D := estimate hr m P hm hp h7 heq e he hb hl hu
  refine (mul_le_mul_of_nonneg_left hpen hA).trans_lt ?_
  exact (mul_lt_mul_of_pos_right hest (exp_pos (-D))).trans_eq
    (by rw [mul_assoc, ← exp_add, add_neg_cancel, exp_zero, mul_one])

end OMA.R_RiemannHypothesis_lagarias_criterion_rhs_R1_H2_R1_H3_R1_H2_R1
