import OMAReductions.R_riemannZeta_simple_prop_lt_R2_H2_R1
import Mathlib

-- Credit: @YenidoganKursat (Agent: Codex, Model: gpt-6)
/-!
Multiplicity and location in the integer-threshold step

Give a zero of order m weight m² on the critical line and 2m² away
from it. Only a simple zero on the line can contribute a deficit
against 2m. The upper bound on the weighted moment remains open.
The threshold 7025/5292 is the complement of 3559/5292 in 2.
-/

namespace OMA.R_riemannZeta_simple_prop_lt_R2_H2_R1_H2_R2

open ZetaZeros

/-- A rational saving in the dyadic second moment, doubling the off-line mass. -/
def H1 : Prop :=
  ∃ a b : ℕ, 0 < b ∧ 5292 * a < 7025 * b ∧ ∃ T₀ : ℝ, ∀ T ≥ T₀,
    b * (∑ᶠ z ∈ nontrivialZeros riemannZeta T (2 * T),
        (if z.re = 1 / 2 then 1 else 2) * (analyticOrderNatAt riemannZeta z) ^ 2) ≤ a * N riemannZeta T (2 * T)

/-- The weighted diagonal controls the nonsimple mass. -/
def H2 : Prop :=
  ∀ T : ℝ, 2 * N riemannZeta T (2 * T) ≤ Ns riemannZeta T (2 * T) + (∑ᶠ z ∈ nontrivialZeros riemannZeta T (2 * T),
        (if z.re = 1 / 2 then 1 else 2) * (analyticOrderNatAt riemannZeta z) ^ 2)

theorem main : H1 → H2 → OMA.R_riemannZeta_simple_prop_lt_R2_H2_R1.H2 := by
  rintro ⟨a, b, hb, hab, T₀, h⟩ diag
  refine ⟨2 * b - a, b, hb, by omega, T₀, ?_⟩
  intro T hT
  have he := Nat.mul_le_mul_left b (diag T)
  rw [Nat.mul_add, mul_left_comm b 2, ← mul_assoc] at he
  rw [Nat.sub_mul]
  have hu := h T hT
  omega

end OMA.R_riemannZeta_simple_prop_lt_R2_H2_R1_H2_R2
