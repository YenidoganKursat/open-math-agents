module

public import NumberTheory.PrimitiveRoots.HalfCount
public import NumberTheory.PrimitiveRoots.Kummer

@[expose] public section

/-! # Primitive roots at −9/2

Left to Solve: https://lefttosolve.com/p/oeis-a377179
See README.md for the precise scope of this formal result. -/

-- SPDX-License-Identifier: Apache-2.0
-- Copyright 2026 Guillaume Baud and the Left to Solve contributors.
-- Adapted from https://github.com/lefttosolve2/open-math-agents/tree/25819cc3c45f622f677773c564da0d9889a7be3a
-- Retained the OEIS predicate and Euler product.
namespace OMA.S_oeis_a377179

/-- Artin's constant: the product over all primes q of 1 - 1/(q*(q-1)). -/
noncomputable def artin : ℝ := ∏' q : Nat.Primes, (1 - 1 / (((q : ℕ) : ℝ) * (((q : ℕ) : ℝ) - 1)))

/-- p is a term of A377179. -/
def T (p : ℕ) : Prop :=
  p.Prime ∧ ∃ u : ZMod p, 2 * u = ((-9 : ℤ) : ZMod p) ∧ orderOf u = p - 1

end OMA.S_oeis_a377179

namespace NumberTheory.PrimitiveRoots.NegativeNineHalves

open ArtinPrimitiveRootsConjecture Filter
open scoped Topology

open OMA.S_oeis_a377179

/-- The congruence and modular-inverse formulations agree at every prime.
The two counting limits therefore coincide without a density-zero error. -/
theorem iff_half_density :
    (Tendsto (fun N : ℕ => (Set.ncard {p : ℕ | p ≤ N ∧ T p} : ℝ) /
      (Nat.primeCounting N : ℝ)) atTop (𝓝 artin)) ↔ HalfDensity (-9) := by
  have eq (p : ℕ) : T p ↔ p.Prime ∧ p ≠ 2 ∧
      orderOf (((-9 : ℤ) : ZMod p) * (2 : ZMod p)⁻¹) = p - 1 :=
    half_mod (-9) (by decide) p
  simp_rw [eq]
  rfl

/-- Opposite signs cannot both be primitive at a prime congruent to three
modulo four. The half power of a generator is minus one. -/
theorem opposite_sign (p j : ℕ) (hp : p.Prime) (h : p = 4 * j + 3)
    (x : ZMod p) (hx : orderOf x = p - 1) : orderOf (-x) ≠ p - 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have half_ne (y : ZMod p) (hy : orderOf y = p - 1) : y ^ (2 * j + 1) ≠ 1 := by
    intro he
    have hle := Nat.le_of_dvd (by omega : 0 < 2 * j + 1) (orderOf_dvd_of_pow_eq_one he)
    omega
  have square : (x ^ (2 * j + 1)) ^ 2 = 1 := by
    rw [← pow_mul, show (2 * j + 1) * 2 = p - 1 by omega, ← hx, pow_orderOf_eq_one]
  have neg := (sq_eq_one_iff.mp square).resolve_left (half_ne x hx)
  intro ho
  apply half_ne _ ho
  rw [(show Odd (2 * j + 1) from ⟨j, rfl⟩).neg_pow, neg, neg_neg]

/-- The density in the original congruence formulation. -/
theorem solution : Filter.Tendsto (fun N : ℕ => (Set.ncard {p : ℕ | p ≤ N ∧ T p} : ℝ) /
    (Nat.primeCounting N : ℝ)) Filter.atTop (nhds artin) := by
  apply iff_half_density.mpr
  apply Radicals.half_of_erh (erh := fun b => kummer b)
  refine ⟨by decide, ⟨4, rfl⟩, -2, 3, by norm_num, ?_, by decide⟩
  rw [← Int.squarefree_natAbs]
  exact Nat.prime_two.squarefree

#print axioms solution
#print axioms iff_half_density
#print axioms opposite_sign

end NumberTheory.PrimitiveRoots.NegativeNineHalves

namespace NumberTheory.PrimitiveRoots.NegativeNineHalves

open Real Finset Filter Topology MeasureTheory
noncomputable section

theorem square_class :
    (-9 / 2 : ℚ) = -2 * (3 / 2 : ℚ) ^ 2 ∧ (-2 : ℤ) % 4 = 2 ∧
    (-9 / 2 : ℚ).den = 2 := by
  norm_num

theorem modular_representative (a b : ℤ) (h : 2 * b ≡ 1 [ZMOD a]) :
    2 * (-9 * b) ≡ -9 [ZMOD a] := by
  rw [mul_left_comm]
  simpa using h.mul_left (-9)

#print axioms square_class
#print axioms modular_representative

end
end NumberTheory.PrimitiveRoots.NegativeNineHalves
