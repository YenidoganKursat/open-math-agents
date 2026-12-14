import NumberTheory.ZetaAndLFunctions.SimpleZeros.Threshold
import NumberTheory.ZetaAndLFunctions.SimpleZeros.Transfer

/-! # Simple zeta zeros in a dyadic interval

Left to Solve: https://lefttosolve.com/p/riemannZeta.simple_prop_lt
See README.md for the precise scope of this formal result. -/

namespace NumberTheory.ZetaAndLFunctions.SimpleZeros

open Real Finset Filter Topology MeasureTheory
open ZetaZeros
noncomputable section

/-- Check both endpoints and multiplicities in the total count. -/
theorem same_window (a b : ℝ) : nontrivialZeros riemannZeta a b = Zeta23.zerosIn a b := by
  ext z
  simp only [nontrivialZeros, Zeta23.zerosIn, Zeta23.IsNontrivialZero, Set.mem_ofPred_eq, and_assoc]

theorem count_eq (a b : ℝ) : N riemannZeta a b = Zeta23.Ncount a b := by
  unfold N
  rw [same_window]
  rfl

theorem simple_eq (a b : ℝ) : Ns riemannZeta a b = Zeta23.N0simple a b := by
  unfold Ns Zeta23.N0simple
  rw [same_window]
  congr 1
  ext z
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Zeta23.zeroMult, ENat.toNat_eq_iff (by decide : 1 ≠ 0),
    Nat.cast_one, and_assoc]

/-- The ten-point estimate gives a strict margin over the threshold.
Below its starting height we use an error that vanishes on the tail. -/
theorem solution : ∃ c > 2 - montgomeryTaylorConst⁻¹, ∃ o : ℝ → ℝ,
    o =o[atTop] (1 : ℝ → ℝ) ∧
      ∀ T > 0, (c - o T) * N riemannZeta T (2 * T) ≤ Ns riemannZeta T (2 * T) := by
  let c : ℝ := 673 / 1000
  let K : ℝ := 427087268273684578806621164366783516828288 /
      634000487577729869848042199009857177734375
  have hgap : c < K := by norm_num [c, K]
  obtain ⟨A, hA⟩ := Opeth.AMFinal.actual_dyadic (K - c) (sub_pos.mpr hgap)
  refine ⟨c, strict_threshold, fun t => if A ≤ t then 0 else c, ?_, ?_⟩
  · apply (Asymptotics.isLittleO_zero (1 : ℝ → ℝ) atTop).congr' ?_ Filter.EventuallyEq.rfl
    filter_upwards [eventually_ge_atTop A] with t ht using (if_pos ht).symm
  · intro t _
    by_cases h : A ≤ t
    · simp only [if_pos h, sub_zero, count_eq, simple_eq]
      have step := hA t h
      change (K - (K - c)) * _ ≤ _ at step
      rw [sub_sub_cancel] at step
      exact step
    · simp [h]

#print axioms solution

theorem moment_ratio :
    let θ : ℚ := 49 / 100
    let I := 1 / 2 + θ / 6
    let J := 1 + θ ^ 2 / 3
    let a := 1 / 2 + θ * I
    let b := 1 / 3 + θ * I + θ ^ 2 * I ^ 2 + J / (12 * θ)
    a ^ 2 / b = 2307949 / 3307949 ∧
    (69 : ℚ) / 100 < a ^ 2 / b ∧ 3 / 2 - 360 / 441 < (69 : ℚ) / 100 := by
  norm_num

theorem moment_lower_bound (first second count : ℝ)
    (hp : 0 < second) (hcs : first ^ 2 ≤ count * second) :
    first ^ 2 / second ≤ count := (div_le_iff₀ hp).mpr hcs

#print axioms moment_ratio
#print axioms moment_lower_bound

end
end NumberTheory.ZetaAndLFunctions.SimpleZeros
