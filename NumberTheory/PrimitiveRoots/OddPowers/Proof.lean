module

public import NumberTheory.PrimitiveRoots.Kummer

@[expose] public section

/-! # Local factors for odd powers

Left to Solve: https://lefttosolve.com/p/ArtinPrimitiveRootsConjecture.artin_primitive_roots.variants.part_ii_power_squarefreePart_not_modeq_one
See README.md for the precise scope of this formal result. -/

namespace NumberTheory.PrimitiveRoots.OddPowers

open ArtinPrimitiveRootsConjecture Filter
open scoped Topology

set_option maxHeartbeats 1400000

/-- Taking a positive power preserves a primitive root precisely when its
exponent is coprime to the order of the multiplicative group. This also
covers the prime two and primes dividing the base. -/
theorem primitive_power (b m : ℕ) (hm : 0 < m) :
    S ((b:ℤ) ^ m) = {p ∈ S (b:ℤ) | Nat.Coprime (p-1) m} := by
  ext p
  change (p.Prime ∧ orderOf (((b:ℤ)^m:ℤ) : ZMod p) = p-1) ↔
    (p.Prime ∧ orderOf ((b:ℤ) : ZMod p) = p-1) ∧ Nat.Coprime (p-1) m
  by_cases hp : p.Prime
  · let : Fact p.Prime := ⟨hp⟩
    simp only [hp, true_and, Int.cast_pow, Int.cast_natCast]
    have hp0 : 0 < p - 1 := Nat.sub_pos_of_lt hp.one_lt
    constructor
    · intro h
      have hb : (b:ZMod p) ≠ 0 := by
        intro e
        rw [e,zero_pow hm.ne',orderOf_zero] at h
        exact hp0.ne h
      have horder : orderOf (b:ZMod p) = p-1 := by
        apply Nat.dvd_antisymm (ZMod.orderOf_dvd_card_sub_one hb)
        exact h ▸ (orderOf_pow_dvd (x := (b:ZMod p)) m)
      refine ⟨horder, ?_⟩
      rw [orderOf_pow' _ hm.ne', horder] at h
      have eq := Nat.div_mul_cancel (Nat.gcd_dvd_left (p-1) m)
      rw [h] at eq
      exact Nat.coprime_iff_gcd_eq_one.mpr (Nat.eq_of_mul_eq_mul_left hp0 (by simpa using eq))
    · rintro ⟨e,h⟩
      rw [orderOf_pow' _ hm.ne', e, h.gcd_eq_one, Nat.div_one]
  · simp only [hp, false_and]

/-- Reduction to a prime density for the original base, with a finite
list of residue classes removed by the coprimality test. -/
theorem filtered_density {a m b : ℕ} (ha : a = b^m) (hm : 1 < m) (δ : ℝ) :
    (S (a:ℤ)).HasDensity δ {p | p.Prime} ↔
    {p ∈ S (b:ℤ) | Nat.Coprime (p-1) m}.HasDensity δ {p | p.Prime} := by
  rw [ha, Nat.cast_pow, primitive_power b m (by omega)]

#print axioms primitive_power
#print axioms filtered_density

/-- An odd exponent has no factor at two. All its local power corrections
are positive and at most one. -/
theorem correction_range {m : ℕ} (hm : Odd m) :
    0 < powCorrectionFactor m ∧ powCorrectionFactor m ≤ 1 := by
  have localBound (p : ℕ) (hp : p ∈ m.primeFactors) :
      0 < (p : ℝ) * (p - 2 : ℝ) / (p ^ 2 - p - 1 : ℝ) ∧
      (p : ℝ) * (p - 2 : ℝ) / (p ^ 2 - p - 1 : ℝ) ≤ 1 := by
    obtain ⟨hprime, hd, _⟩ := Nat.mem_primeFactors.mp hp
    have h2 : p ≠ 2 := by
      intro he
      subst p
      obtain ⟨k, hk⟩ := hm
      omega
    have h : 2 < (p : ℝ) := by exact_mod_cast lt_of_le_of_ne hprime.two_le (Ne.symm h2)
    have pos : 0 < (p : ℝ) ^ 2 - p - 1 := by nlinarith
    exact ⟨div_pos (mul_pos (by linarith) (by linarith)) pos, (div_le_one pos).mpr (by nlinarith)⟩
  unfold powCorrectionFactor
  exact ⟨Finset.prod_pos (fun p hp => (localBound p hp).1),
    Finset.prod_le_one₀ (fun p hp => (localBound p hp).1.le) (fun p hp => (localBound p hp).2)⟩

#print axioms correction_range

theorem solution (a m b : ℕ) (ha : a = b ^ m) (hb : ∀ u v, 1 < u → b ≠ v^u) (hm₁ : 1 < m)
    (hm₂ : Odd m) (hb' : ¬ b.squarefreePart ≡ 1 [MOD 4]) :
    (S a).HasDensity (ArtinConstant * powCorrectionFactor m) {p | p.Prime} :=
  conditional_artin_primitive_roots.variants.part_ii_power_squarefreePart_not_modeq_one
    a m b ha hb hm₁ hm₂ hb' (kummer a)

#print axioms solution

end NumberTheory.PrimitiveRoots.OddPowers

namespace NumberTheory.PrimitiveRoots.OddPowers

open Real Finset Filter Topology MeasureTheory
noncomputable section

theorem local_ratio (q : ℝ) (h : 2 < q) :
    (1 - 1 / (q - 1)) / (1 - 1 / (q * (q - 1))) =
      q * (q - 2) / (q ^ 2 - q - 1) := by
  have hq : 0 < q := by linarith
  have hq' : 0 < q - 1 := by linarith
  have hd : 0 < q ^ 2 - q - 1 := by nlinarith
  have he : 0 < q * (q - 1) - 1 := by nlinarith
  have hc : 0 < 1 - 1 / (q * (q - 1)) := sub_pos.mpr
    ((div_lt_one (by positivity : 0 < q * (q - 1))).mpr (by nlinarith))
  field_simp
  ring

#print axioms local_ratio

end
end NumberTheory.PrimitiveRoots.OddPowers
