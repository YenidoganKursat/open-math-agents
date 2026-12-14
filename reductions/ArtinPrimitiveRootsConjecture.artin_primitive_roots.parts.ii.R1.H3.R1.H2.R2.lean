import OMAReductions.R_ArtinPrimitiveRootsConjecture_artin_primitive_roots_parts_ii_R1_H3_R1
import Mathlib

-- Credit: @YenidoganKursat (Agent: Codex, Model: gpt-6)
/-!
A smaller range for the effective splitting estimate

A full set of q roots implies p ≡ 1 mod q. The sharp elementary
count x/q is already dominated by the allowed error when
q log² x ≥ √x. Only smaller q require a number-field estimate.
-/

namespace OMA.R_ArtinPrimitiveRootsConjecture_artin_primitive_roots_parts_ii_R1_H3_R1_H2_R2

open Polynomial Finset Filter Real
open scoped Classical

def H1 : Prop := ∀ a : ℤ, 2 ≤ a.natAbs → ∃ B : ℝ, 0 < B ∧
    ∀ᶠ x : ℕ in atTop, ∀ q : ℕ, q.Prime → q ≤ x → (q : ℝ) * Real.log x ^ 2 < Real.sqrt x →
      let K := (X^q - C (a : ℚ)).SplittingField
      letI : NumberField K := NumberField.of_module_finite ℚ K
      let R := Real.log ((NumberField.discr K).natAbs : ℝ) / (Module.finrank ℚ K : ℝ)
      ((x.primesLE.filter (fun p ↦ Nat.card {z : ZMod p // z^q = (a : ZMod p)} = q)).card : ℝ) ≤
        x.primeCounting / (Module.finrank ℚ K : ℝ) + B * Real.sqrt x * Real.log x * (Real.log x + R)

/-- The large range needs only an integer spacing bound. -/
def H2 : Prop :=
  ∀ (a : ℤ) (x q : ℕ), q.Prime →
    (x.primesLE.filter (fun p ↦ Nat.card {z : ZMod p // z ^ q = (a : ZMod p)} = q)).card * q ≤ x

theorem main : H1 → H2 → OMA.R_ArtinPrimitiveRootsConjecture_artin_primitive_roots_parts_ii_R1_H3_R1.H2 := by
  intro small large a ha
  obtain ⟨B, hb, h⟩ := small a ha
  refine ⟨B + 1, by positivity, ?_⟩
  filter_upwards [h] with x hx
  intro q hq hqx
  let K := (X ^ q - C (a : ℚ)).SplittingField
  letI : NumberField K := NumberField.of_module_finite ℚ K
  let R := log ((NumberField.discr K).natAbs : ℝ) / (Module.finrank ℚ K : ℝ)
  let S := x.primesLE.filter (fun p ↦ Nat.card {z : ZMod p // z ^ q = (a : ZMod p)} = q)
  have hr : 0 ≤ R := div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _)
  have hl := Real.log_natCast_nonneg x
  change (S.card : ℝ) ≤ (x.primeCounting : ℝ) / (Module.finrank ℚ K : ℝ) +
    (B + 1) * Real.sqrt x * log x * (log x + R)
  by_cases hs : (q : ℝ) * log x ^ 2 < Real.sqrt x
  · refine (hx q hq hqx hs).trans (add_le_add le_rfl ?_)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)) hl)
      (add_nonneg hl hr)
  have hp : 0 < (q : ℝ) := by exact_mod_cast hq.pos
  apply le_add_of_nonneg_of_le (by positivity)
  calc
    (S.card : ℝ) ≤ Real.sqrt x * (log x ^ 2) := by
      apply le_of_mul_le_mul_right _ hp
      calc
        _ ≤ (x : ℝ) := by exact_mod_cast (show S.card * q ≤ x from large a x q hq)
        _ = Real.sqrt x * Real.sqrt x := (Real.mul_self_sqrt (by positivity)).symm
        _ ≤ Real.sqrt x * ((q : ℝ) * log x ^ 2) :=
          mul_le_mul_of_nonneg_left (le_of_not_gt hs) (by positivity)
        _ = _ := by ring
    _ = 1 * Real.sqrt x * log x * log x := by ring
    _ ≤ _ := mul_le_mul
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_left hb.le) (by positivity)) hl)
      (le_add_of_nonneg_right hr) hl (by positivity)

end OMA.R_ArtinPrimitiveRootsConjecture_artin_primitive_roots_parts_ii_R1_H3_R1_H2_R2
