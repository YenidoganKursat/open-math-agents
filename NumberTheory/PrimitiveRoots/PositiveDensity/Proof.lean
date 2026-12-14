module

public import NumberTheory.PrimitiveRoots.ArtinConstant.Proof

@[expose] public section

/-! # Positive density in Artin’s conjecture

Left to Solve: https://lefttosolve.com/p/ArtinPrimitiveRootsConjecture.artin_primitive_roots.parts.i
See README.md for the precise scope of this formal result. -/

namespace NumberTheory.PrimitiveRoots.PositiveDensity

open ArtinPrimitiveRootsConjecture Filter
open scoped Topology

/-- On the uncorrected square classes the second density statement gives
a strictly positive density with an explicit witness. -/
theorem positive_of_uncorrected (formula : Uncorrected)
    (a a₀ b : ℤ) (ha : a = a₀ * b ^ 2)
    (hp : ∀ (n : ℤ) (m : ℕ), m ≠ 1 → a ≠ n ^ m)
    (hs : Squarefree a₀) (hc : ¬a₀ ≡ 1 [ZMOD 4]) :
    ∃ x > 0, (S a).HasDensity x {p | p.Prime} :=
  ⟨_, ArtinConstant.constant_pos, formula a a₀ b ha hp hs hc⟩

#print axioms positive_of_uncorrected

theorem solution (a : ℤ) (ha : ¬IsSquare a) (ha' : a ≠ -1) :
    ∃ x > 0, (S a).HasDensity x {p | p.Prime} :=
  conditional_artin_primitive_roots.parts.i a ha ha' (kummer a)

#print axioms solution

end NumberTheory.PrimitiveRoots.PositiveDensity

namespace NumberTheory.PrimitiveRoots.PositiveDensity

open Real Finset Filter Topology MeasureTheory
noncomputable section

/-- Positivity after the finite exceptional factors have been separated. -/
theorem corrected_density_pos {ι : Type*} (s : Finset ι) (p : ι → ℝ)
    (A c : ℝ) (hA : 0 < A) (hc : c < 1) (hp : ∀ i ∈ s, 2 < p i) :
    0 < A * (∏ i ∈ s, p i * (p i - 2) / (p i ^ 2 - p i - 1)) * (1 - c) := by
  refine mul_pos (mul_pos hA (Finset.prod_pos fun i hi => ?_)) (sub_pos.mpr hc)
  have h := hp i hi
  exact div_pos (mul_pos (by linarith) (by linarith)) (by nlinarith)

#print axioms corrected_density_pos

end
end NumberTheory.PrimitiveRoots.PositiveDensity
