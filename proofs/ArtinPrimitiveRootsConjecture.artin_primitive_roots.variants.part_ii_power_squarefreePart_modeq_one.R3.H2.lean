import OMAReductions.R_ArtinPrimitiveRootsConjecture_artin_primitive_roots_variants_part_ii_power_squarefreePart_modeq_one_R3
import Mathlib

-- Credit: @YenidoganKursat (Agent: Codex, Model: gpt-6)
/-!
Factoring the marked Euler product for an odd exponent.
-/

open ArtinPrimitiveRootsConjecture

theorem OMA.solution : OMA.R_ArtinPrimitiveRootsConjecture_artin_primitive_roots_variants_part_ii_power_squarefreePart_modeq_one_R3.H2 := by
  intro b m hm ho hs
  let w := (fun q : ℕ => ((q : ℝ) - 1) / ((q : ℝ) ^ 2 - q - 1))
  let u := (fun q : ℕ => if q ∈ b.squarefreePart.primeFactors then 1 / (1 + (q : ℝ) - q ^ 2) else (1 : ℝ))
  let d := (-ArtinConstant * ∏ q ∈ b.squarefreePart.primeFactors \ m.primeFactors,
      (1 / (1 + (q : ℝ) - q ^ 2)))
  have hd : b.squarefreePart ≠ 0 := by
    change b.squarefreePart % 4 = 1 % 4 at hs
    omega
  have val : (∏ q ∈ m.primeFactors, (u q - w q)) =
      powCorrectionFactor m * ∏ q ∈ (b.squarefreePart.gcd m).primeFactors, (1 / (2 - (q : ℝ))) := by
    rw [Nat.primeFactors_gcd hd (by omega), Finset.inter_comm, ← Finset.prod_ite_mem]
    unfold powCorrectionFactor
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl ?_
    intro p hp
    have h2 : 2 < p := by
      obtain ⟨hpr, hdv, _⟩ := Nat.mem_primeFactors.mp hp
      have := hpr.two_le
      by_contra! h
      have h' : p = 2 := by omega
      rw [h'] at hdv
      obtain ⟨t, ht⟩ := ho
      omega
    have he : (2 : ℝ) < p := by exact_mod_cast h2
    have hx : (p : ℝ) ^ 2 - p - 1 ≠ 0 := by nlinarith
    have hy : 1 + (p : ℝ) - p ^ 2 ≠ 0 := by nlinarith
    have hz : 2 - (p : ℝ) ≠ 0 := by linarith
    dsimp [u,w]
    split_ifs
    · rw [show 1 + (p : ℝ) - p ^ 2 = -((p : ℝ) ^ 2 - p - 1) by ring,
        div_neg, ← neg_div, ← sub_div, mul_one_div, div_right_comm, div_left_inj' hx, eq_div_iff hz]
      ring
    · rw [mul_one, eq_div_iff hx, sub_mul, div_mul_cancel₀ _ hx]
      ring
  change ArtinConstant * powCorrectionFactor m + d * (∏ q ∈ m.primeFactors, (u q - w q)) = _
  rw [val]
  unfold entanglementFactor
  dsimp [d]
  ring
