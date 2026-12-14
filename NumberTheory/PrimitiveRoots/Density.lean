module

public import Mathlib
public import FormalConjecturesProofs.Artin.PalomarSharedDefs
public import FormalConjecturesProofs.Erdos12DivisibilityFC

@[expose] public section

/-! # Density relative to the primes
The declarations for density, the prime set and the Euler factors are
the shared Formal Conjectures definitions in Skyler Niedzielski's
formalization. The denominator below is handled by reduction modulo p. -/

open Filter
open scoped Topology

namespace ArtinPrimitiveRootsConjecture

/-- The positive-density target, with density measured relative to the primes. -/
def PositiveDensity : Prop :=
  ∀ a : ℤ, ¬ IsSquare a → a ≠ -1 → ∃ x > 0, (S a).HasDensity x {p | p.Prime}

/-- The uncorrected density target. -/
def Uncorrected : Prop :=
  ∀ (a a₀ b : ℤ), a = a₀ * b ^ 2 →
    (∀ (n : ℤ) (m : ℕ), m ≠ 1 → a ≠ n ^ m) → Squarefree a₀ → ¬a₀ ≡ 1 [ZMOD 4] →
      (S a).HasDensity ArtinConstant {p | p.Prime}

/-- Natural prime density for the rational base a/2, omitting the prime two. -/
def HalfDensity (a : ℤ) : Prop :=
  Tendsto (fun N : ℕ =>
    (Set.ncard {p : ℕ | p ≤ N ∧ p.Prime ∧ p ≠ 2 ∧
      orderOf ((a : ZMod p) * (2 : ZMod p)⁻¹) = p - 1} : ℝ) / Nat.primeCounting N)
    atTop (𝓝 ArtinConstant)

/-- A solution of the congruence for an odd numerator is unique at every
allowed prime. The exceptional prime has no solution. -/
theorem half_mod (a : ℤ) (ha : (a : ZMod 2) ≠ 0) (p : ℕ) :
    (p.Prime ∧ ∃ u : ZMod p, 2 * u = (a : ZMod p) ∧ orderOf u = p - 1) ↔
    p.Prime ∧ p ≠ 2 ∧ orderOf ((a : ZMod p) * (2 : ZMod p)⁻¹) = p - 1 := by
  by_cases hp : p.Prime
  · by_cases he : p = 2
    · subst p
      have zero : (2 : ZMod 2) = 0 := by decide
      simp [zero, Ne.symm ha]
    have : Fact p.Prime := ⟨hp⟩
    have ne : (2 : ZMod p) ≠ 0 := by
      intro h
      have dvd := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
      have sz := Nat.le_of_dvd (by decide : 0 < 2) dvd
      have := hp.two_le
      omega
    have recover : 2 * ((a : ZMod p) * (2 : ZMod p)⁻¹) = a := by
      rw [mul_left_comm, mul_inv_cancel₀ ne, mul_one]
    constructor
    · rintro ⟨_, u, hu, hu'⟩
      have eq := mul_left_cancel₀ ne (recover.trans hu.symm)
      exact ⟨hp, he, eq.symm ▸ hu'⟩
    · rintro ⟨_, _, h⟩
      exact ⟨hp, _, recover, h⟩
  · simp [hp]

end ArtinPrimitiveRootsConjecture
