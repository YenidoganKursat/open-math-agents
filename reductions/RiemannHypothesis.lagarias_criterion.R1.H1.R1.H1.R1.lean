import OMAReductions.R_RiemannHypothesis_lagarias_criterion_R1_H1_R1
import Mathlib

-- Credit: @YenidoganKursat (Agent: Codex, Model: gpt-6)
/-!
Prime-power exchanges in the forward Lagarias implication

Take the first violation of Robin's bound after 5040. Monotonicity of
log log forces a strict record of σ(n)/n on this interval. If q^k is
an exact prime-power block, replacing it by p^k for an absent smaller
prime p cannot leave the result above 5040. No assertion about records
at or below the exceptional endpoint is needed.
-/

namespace OMA.R_RiemannHypothesis_lagarias_criterion_R1_H1_R1_H1_R1

open Real
open scoped ArithmeticFunction.sigma

/-- A full prime-power exchange increases or preserves the normalized sum. -/
def H1 : Prop :=
  ∀ p q k r : ℕ, p.Prime → q.Prime → p < q → p.Coprime r → q.Coprime r →
    σ 1 (q ^ k * r) * (p ^ k * r) ≤ σ 1 (p ^ k * r) * (q ^ k * r)

/-- The only candidates are strict records admitting no admissible exchange. -/
def H2 : Prop :=
  RiemannHypothesis → ∀ n : ℕ, 5040 < n →
    (∀ m : ℕ, 5040 < m → m < n → σ 1 m * n < σ 1 n * m) →
    (∀ p q k r : ℕ, p.Prime → q.Prime → p < q → 0 < k →
      p.Coprime r → q.Coprime r → n = q ^ k * r → p ^ k * r ≤ 5040) →
    (σ 1 n : ℝ) < exp eulerMascheroniConstant * n * log (log n)

theorem main : H1 → H2 → OMA.R_RiemannHypothesis_lagarias_criterion_R1_H1_R1.H1 := by
  intro exchange record rh n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    by_cases hr : ∀ m : ℕ, 5040 < m → m < n → σ 1 m * n < σ 1 n * m
    · apply record rh n hn hr
      intro p q k r hp hq hlt hk hp' hq' he
      subst n
      have hr0 : 0 < r := Nat.pos_of_ne_zero (by intro h; simp [h] at hn)
      by_contra! hbig
      have hlt' := Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_left hlt hk.ne') hr0
      exact (not_lt_of_ge (exchange p q k r hp hq hlt hp' hq')) (hr _ hbig hlt')
    push Not at hr
    obtain ⟨m, hm, hmn, hdom⟩ := hr
    have hm' : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
    have hm1 : (1 : ℝ) < m := by exact_mod_cast (show 1 < m by omega)
    have hlog := log_le_log (log_pos hm1)
      (log_le_log hm' (Nat.cast_le.mpr hmn.le))
    have hc : (σ 1 n : ℝ) * m ≤ (σ 1 m : ℝ) * n := by exact_mod_cast hdom
    apply lt_of_mul_lt_mul_right _ hm'.le
    calc
      _ ≤ _ := hc
      _ < exp eulerMascheroniConstant * m * log (log m) * n :=
        mul_lt_mul_of_pos_right (ih m hmn hm) hn'
      _ ≤ exp eulerMascheroniConstant * m * log (log n) * n :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog (by positivity)) hn'.le
      _ = _ := by ring

end OMA.R_RiemannHypothesis_lagarias_criterion_R1_H1_R1_H1_R1
