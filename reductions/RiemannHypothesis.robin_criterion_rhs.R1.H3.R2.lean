import OMAReductions.R_RiemannHypothesis_robin_criterion_rhs_R1
import Mathlib

-- Credit: @YenidoganKursat (Agent: Codex, Model: gpt-6)
/-!
A finite prime-exponent criterion for the unconditional Robin extremum

The remaining inequality quantifies over a prime endpoint, a real
exponent and a valuation profile. The condition on the weighted log
sum retains the original cutoff 5040. Both Euler products are positive,
so logarithmic separation loses no information.
-/

namespace OMA.R_RiemannHypothesis_robin_criterion_rhs_R1_H3_R2

-- SPDX-License-Identifier: Apache-2.0
-- Copyright 2026 Guillaume Baud and the Left to Solve contributors.
-- The local extremality conditions and structural identity in H1 are adapted from
-- RiemannHypothesis.lagarias_criterion_rhs.R1.H2.R1.H3.R1, including the proof
-- of its first step, at a3d5b3894d58c268d29f1a953581ba5d7152075b.

open Real
open scoped ArithmeticFunction.sigma

def H1 : Prop :=
  ∀ m : ℕ, 5040 < m → 4 ≤ m.primeFactors.card →
    ∀ e : ℝ, 0 < e → e ≤ (1 : ℝ) / 28 →
      (∀ k : ℕ, 0 < k → (σ 1 k : ℝ) / k / (k : ℝ) ^ e ≤ (σ 1 m : ℝ) / m / (m : ℝ) ^ e) →
      ∃ P : ℕ, P.Prime ∧ 7 ≤ P ∧ m.primeFactors = Nat.primesLE P ∧
        (∀ p ∈ Nat.primesLE P,
          1 ≤ m.factorization p ∧
          ((p : ℝ) ^ (m.factorization p + 2) - 1) / ((p : ℝ) ^ (m.factorization p + 1) - 1) ≤
            (p : ℝ) ^ (1 + e) ∧
          (p : ℝ) ^ (1 + e) ≤
            ((p : ℝ) ^ (m.factorization p + 1) - 1) / ((p : ℝ) ^ (m.factorization p) - 1)) ∧
        (∀ q : ℕ, q.Prime → P < q → 1 + 1 / (q : ℝ) ≤ (q : ℝ) ^ e) ∧
        (σ 1 m : ℝ) / m =
          (∏ p ∈ Nat.primesLE P, ((p : ℝ) / ((p : ℝ) - 1))) *
            (∏ p ∈ Nat.primesLE P, (1 - ((p : ℝ) ^ (m.factorization p + 1))⁻¹)) ∧
        Real.log (m : ℝ) = ∑ p ∈ Nat.primesLE P, (m.factorization p : ℝ) * Real.log (p : ℝ)
/-- A finite log-sum inequality using exponent profiles, without a divisor sum. -/
def H2 : Prop :=
  ∀ P : ℕ, P.Prime → 7 ≤ P → ∀ e : ℝ, 0 < e → e ≤ (1 : ℝ) / 28 →
    ∀ a : ℕ → ℕ, log 5040 < (∑ p ∈ Nat.primesLE P, (a p : ℝ) * log (p : ℝ)) →
        (∀ p ∈ Nat.primesLE P,
          1 ≤ a p ∧
          ((p : ℝ) ^ (a p + 2) - 1) / ((p : ℝ) ^ (a p + 1) - 1) ≤
            (p : ℝ) ^ (1 + e) ∧
          (p : ℝ) ^ (1 + e) ≤
            ((p : ℝ) ^ (a p + 1) - 1) / ((p : ℝ) ^ (a p) - 1)) →
        (∀ q : ℕ, q.Prime → P < q → 1 + 1 / (q : ℝ) ≤ (q : ℝ) ^ e) →
        (∑ p ∈ Nat.primesLE P,
          (log ((p : ℝ) / ((p : ℝ) - 1)) + log (1 - ((p : ℝ) ^ (a p + 1))⁻¹))) <
        eulerMascheroniConstant +
          log (log (∑ p ∈ Nat.primesLE P, (a p : ℝ) * log (p : ℝ)))

theorem main : H1 → H2 → OMA.R_RiemannHypothesis_robin_criterion_rhs_R1.H3 := by
  rintro structureLemma profile m hm hc ⟨e, he, he', hmax⟩
  obtain ⟨P, hp, h7, _, ha, hout, hs, hL⟩ := structureLemma m hm hc e he he' hmax
  have hm' : (5040 : ℝ) < m := by exact_mod_cast hm
  have hp0 : (0 : ℝ) < m := by linarith
  have hlog : 1 < log (m : ℝ) := (lt_log_iff_exp_lt hp0).mpr (by linarith [exp_one_lt_three])
  have ht := profile P hp h7 e he he' m.factorization
    (by rw [← hL]; exact log_lt_log (by norm_num) hm') ha hout
  have hpos : 0 < (σ 1 m : ℝ) / m :=
    div_pos (by exact_mod_cast ArithmeticFunction.sigma_pos 1 m (by omega)) hp0
  have hpp (p : ℕ) (h : p ∈ Nat.primesLE P) : 1 < (p : ℝ) := by
    exact_mod_cast (Nat.mem_primesLE.mp h).2.one_lt
  have hA (p : ℕ) (h : p ∈ Nat.primesLE P) : 0 < (p : ℝ) / ((p : ℝ) - 1) :=
    div_pos (by linarith [hpp p h]) (sub_pos.mpr (hpp p h))
  have hB (p : ℕ) (h : p ∈ Nat.primesLE P) :
      0 < 1 - ((p : ℝ) ^ (m.factorization p + 1))⁻¹ :=
    sub_pos.mpr (inv_lt_one_of_one_lt₀ (one_lt_pow₀ (hpp p h) (Nat.succ_ne_zero _)))
  have hv : (σ 1 m : ℝ) / m < exp eulerMascheroniConstant * log (log m) := by
    have hll := log_pos hlog
    apply (log_lt_log_iff hpos (mul_pos (exp_pos _) hll)).mp
    rw [hs, log_mul (Finset.prod_pos hA).ne' (Finset.prod_pos hB).ne',
      log_prod (fun p hh => (hA p hh).ne'), log_prod (fun p hh => (hB p hh).ne'),
      log_mul (exp_pos _).ne' hll.ne', log_exp, hL]
    rw [Finset.sum_add_distrib] at ht
    exact ht
  rw [div_lt_iff₀ hp0] at hv
  exact hv.trans_eq (by ring)

end OMA.R_RiemannHypothesis_robin_criterion_rhs_R1_H3_R2
