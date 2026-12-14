module

public import NumberTheory.PrimitiveRoots.ArtinConstant.Proof

@[expose] public section

/-! # Negative integers in OEIS A120629

Left to Solve: https://lefttosolve.com/p/oeis-a120629
See README.md for the precise scope of this formal result. -/

-- SPDX-License-Identifier: Apache-2.0
-- Copyright 2026 Guillaume Baud and the Left to Solve contributors.
-- Adapted from https://github.com/lefttosolve2/open-math-agents/tree/25819cc3c45f622f677773c564da0d9889a7be3a
-- Definitions of OEIS A120629 by @prbuckley, retained without the conjecture.
namespace OMA.S_oeis_a120629

/-- Membership in A120629: `-k` is not a perfect power, and the squarefree part of
`-k` is not congruent to 1 modulo 4. -/
def IsA120629 (k : ℕ) : Prop :=
  0 < k ∧
    (∀ n : ℤ, ∀ m : ℕ, 1 < m → (-k : ℤ) ≠ n ^ m) ∧
      ∃ a0 b : ℤ, (-k : ℤ) = a0 * b ^ 2 ∧ Squarefree a0 ∧ ¬ a0 ≡ 1 [ZMOD 4]

/-- Artin's constant (OEIS A005596). -/
noncomputable def artinConstant : ℝ :=
  ∏' p : Nat.Primes, (1 - 1 / (((p : ℕ) : ℝ) * (((p : ℕ) : ℝ) - 1)))

/-- The integer `a` is a primitive root modulo the prime `p`. -/
def IsPrimitiveRootMod (a : ℤ) (p : ℕ) : Prop :=
  p.Prime ∧ orderOf (a : ZMod p) = p - 1

/-- Number of primes strictly less than `N` at which `a` is a primitive root. -/
noncomputable def primitiveRootPrimeCount (a : ℤ) (N : ℕ) : ℕ :=
  open Classical in ((Finset.range N).filter (fun p => IsPrimitiveRootMod a p)).card

/-- Number of primes strictly less than `N`. -/
noncomputable def primeCountLt (N : ℕ) : ℕ :=
  open Classical in ((Finset.range N).filter Nat.Prime).card

end OMA.S_oeis_a120629

namespace NumberTheory.PrimitiveRoots.NegativeIntegers

open ArtinPrimitiveRootsConjecture Filter
open scoped Topology

open OMA.S_oeis_a120629

private theorem count_set (P : ℕ → Prop) [DecidablePred P] (N : ℕ) :
    ((Finset.range N).filter P).card = ({p | P p} ∩ Set.Iio N).ncard := by
  have eq : (↑((Finset.range N).filter P) : Set ℕ) = {p | P p} ∩ Set.Iio N := by
    ext p
    simp [and_comm]
  rw [← eq, Set.ncard_coe_finset]

/-- The strict cutoff in the OEIS counts agrees at every natural number
with the partial density in the Artin statement. -/
theorem quotient_eq (a : ℤ) (N : ℕ) :
    (primitiveRootPrimeCount a N : ℝ) / (primeCountLt N : ℝ) =
      (S a).partialDensity {p | p.Prime} N := by
  classical
  have sub : S a ⊆ {p | p.Prime} := fun _ h => h.1
  unfold primitiveRootPrimeCount primeCountLt Set.partialDensity
  rw [count_set, count_set, Set.inter_eq_self_of_subset_left sub]
  rfl

/-- Reduce the entire signed OEIS statement to the uncorrected formula. -/
theorem of_uncorrected (formula : Uncorrected) :
    ∀ k : ℕ, IsA120629 k →
      Tendsto (fun N : ℕ => (primitiveRootPrimeCount (-k : ℤ) N : ℝ) / (primeCountLt N : ℝ))
        atTop (𝓝 artinConstant) := by
  rintro k ⟨hk, hp, a₀, b, ha, hs, hc⟩
  have hpower : ∀ (n : ℤ) (m : ℕ), m ≠ 1 → (-k : ℤ) ≠ n ^ m := by
    intro n m hm
    by_cases hz : m = 0
    · subst m
      rw [pow_zero]
      omega
    · exact hp n m (by omega)
  simp_rw [quotient_eq]
  exact formula (-k) a₀ b ha hpower hs hc

#print axioms quotient_eq
#print axioms of_uncorrected

theorem solution :
    ∀ k : ℕ, IsA120629 k →
      Filter.Tendsto
        (fun N : ℕ => (primitiveRootPrimeCount (-k : ℤ) N : ℝ) / (primeCountLt N : ℝ))
        Filter.atTop (nhds artinConstant) :=
  of_uncorrected NumberTheory.PrimitiveRoots.ArtinConstant.solution

#print axioms solution

end NumberTheory.PrimitiveRoots.NegativeIntegers

namespace NumberTheory.PrimitiveRoots.NegativeIntegers

open Real Finset Filter Topology MeasureTheory
noncomputable section

/-- If the signed square class is even, the odd-discriminant correction is absent. -/
theorem even_class (k : ℤ) (hk : Even k) :
    ¬ k ≡ 1 [ZMOD 4] := by
  obtain ⟨j, rfl⟩ := hk
  intro h
  have hd := Int.modEq_iff_dvd.mp h
  obtain ⟨a, ha⟩ := hd
  omega

theorem negative_class (d : ℤ) (hd : ¬ d ≡ 3 [ZMOD 4]) :
    ¬ -d ≡ 1 [ZMOD 4] := by
  intro h
  obtain ⟨a, ha⟩ := Int.modEq_iff_dvd.mp h
  apply hd
  rw [Int.modEq_iff_dvd]
  exact ⟨1-a, by linarith⟩

#print axioms even_class
#print axioms negative_class

end
end NumberTheory.PrimitiveRoots.NegativeIntegers
