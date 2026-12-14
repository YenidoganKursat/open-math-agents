module

public import NumberTheory.PrimitiveRoots.Kummer
public import NumberTheory.PrimitiveRoots.CombinedSieve

@[expose] public section

/-! # Primitive roots in arithmetic progressions

Left to Solve: https://lefttosolve.com/p/oeis-a399926
See README.md for the precise scope of this formal result. -/

-- SPDX-License-Identifier: Apache-2.0
-- Copyright 2026 Guillaume Baud and the Left to Solve contributors.
-- Adapted from https://github.com/lefttosolve2/open-math-agents/tree/25819cc3c45f622f677773c564da0d9889a7be3a
-- Definitions by @Andolini001 from statements/oeis-a399926.lean.

namespace NumberTheory.PrimitiveRoots.Progressions

open OMA.S_oeis_a399926 Filter Topology
noncomputable section

/-- The reciprocity sign for a negative squarefree kernel is absorbed by the
character of -1 when the signed kernel is one modulo four. -/
private theorem reciprocity {c : ℤ} (h : c % 4 = 1) {m : ℕ} (hm : Odd m) :
    jacobiSym c m = jacobiSym m c.natAbs := by
  rcases Int.natAbs_eq c with hc | hc
  · have h4 : c.natAbs % 4 = 1 := by omega
    nth_rw 1 [hc]
    exact jacobiSym.quadratic_reciprocity_one_mod_four h4 hm
  · have h4 : c.natAbs % 4 = 3 := by omega
    have hm' := Nat.odd_iff.mp hm
    nth_rw 1 [hc]
    rw [jacobiSym.neg _ hm]
    rcases (show m % 4 = 1 ∨ m % 4 = 3 by omega) with h1|h3
    · rw [ZMod.χ₄_nat_one_mod_four h1, one_mul]
      exact jacobiSym.quadratic_reciprocity_one_mod_four' (Nat.odd_iff.mpr (by omega)) h1
    · rw [ZMod.χ₄_nat_three_mod_four h3,
        jacobiSym.quadratic_reciprocity_three_mod_four h4 h3, neg_one_mul, neg_neg]

private theorem two_symbol {c : ℤ} (h : c % 4 = 1) :
    symbolAtTwo c = jacobiSym 2 c.natAbs := by
  have hodd : Odd c.natAbs := Nat.odd_iff.mpr (by omega)
  rw [jacobiSym.at_two hodd, ZMod.χ₈_nat_eq_if_mod_eight]
  unfold symbolAtTwo
  split_ifs <;> omega

private theorem odd_kernel {c : ℤ} (h : c % 4 = 1) {m : ℕ} (hm : m ≠ 0) :
    kronecker c m = jacobiSym m c.natAbs := by
  let u := m / 2 ^ (m.factorization 2)
  have hn : ¬ 2 ∣ u := Nat.not_dvd_ordCompl Nat.prime_two hm
  have hu : Odd u := Nat.odd_iff.mpr (by omega)
  have he : (2:ℤ) ^ (m.factorization 2) * u = m := by
    exact_mod_cast Nat.ordProj_mul_ordCompl_eq_self m 2
  change symbolAtTwo c ^ (m.factorization 2) * jacobiSym c u = _
  rw [two_symbol h, reciprocity h hu, ← jacobiSym.pow_left, ← jacobiSym.mul_left, he]

/-- Quadratic reciprocity makes the symbol constant on the progression. -/
theorem symbol_on_progression {c : ℤ} {p m n : ℕ} (hc : c ≠ 1)
    (hd : (if c % 4 = 1 then c else 4*c) ∣ (n : ℤ))
    (hm : Nat.Coprime m n) (hp : Odd p) (he : p ≡ m [MOD n]) :
    jacobiSym c p = kronecker c m := by
  by_cases h : c % 4 = 1
  · rw [ite_eq_left h] at hd
    have d : c.natAbs ∣ n := by simpa using Int.natAbs_dvd_natAbs.mpr hd
    have hz : m ≠ 0 := by
      rintro rfl
      have hn : n = 1 := by simpa using hm
      rw [hn] at d
      have := Nat.eq_one_of_dvd_one d
      omega
    rw [reciprocity h hp, odd_kernel h hz]
    apply jacobiSym.mod_left'
    have eq : p % c.natAbs = m % c.natAbs := he.of_dvd d
    exact_mod_cast eq
  · rw [ite_eq_right h] at hd
    have d : 4 * c.natAbs ∣ n := by
      simpa [Int.natAbs_mul] using Int.natAbs_dvd_natAbs.mpr hd
    have d2 : 2 ∣ n := dvd_trans (dvd_mul_of_dvd_left (by decide : 2 ∣ 4) _) d
    have h2 : ¬ 2 ∣ m := by
      intro hd'
      have hdiv := Nat.dvd_gcd hd' d2
      rw [hm.gcd_eq_one] at hdiv
      omega
    have mo : Odd m := Nat.odd_iff.mpr (by omega)
    unfold kronecker
    rw [Nat.factorization_eq_zero_of_not_dvd h2, pow_zero, pow_zero, Nat.div_one, one_mul,
      jacobiSym.mod_right c hp, jacobiSym.mod_right c mo]
    exact congrArg (jacobiSym c) (he.of_dvd d)

private theorem square_excluded {p : ℕ} [Fact p.Prime] (hp : Odd p)
    {g : ZMod p} (hs : IsSquare g) (h : IsPrimitiveRoot g (p - 1)) : False := by
  have hprime : p.Prime := Fact.out
  have hp2 := hprime.two_le
  obtain ⟨j, hj⟩ := hp
  obtain ⟨b, rfl⟩ := hs
  have hb : b ≠ 0 := by
    intro he
    have hz := h.pow_eq_one
    rw [he, zero_mul, zero_pow (by omega : p - 1 ≠ 0)] at hz
    exact zero_ne_one hz
  have hd : p - 1 ∣ j := h.dvd_of_pow_eq_one j <| by
    rw [← sq, ← pow_mul, show 2*j = p - 1 by omega]
    exact ZMod.pow_card_sub_one_eq_one hb
  have := Nat.le_of_dvd (by omega : 0 < j) hd
  omega

/-- If the character is +1, at most the prime two can contribute. -/
theorem count_le_one {c : ℤ} (b : ℕ) {n m : ℕ} (hc : c ≠ 1)
    (hd : (if c % 4 = 1 then c else 4*c) ∣ (n : ℤ))
    (hm : Nat.Coprime m n) (hk : kronecker c m = 1) (x : ℕ) :
    primeCount ((b : ℤ)^2 * c) n m x ≤ 1 := by
  unfold primeCount
  refine le_trans ?_ (le_of_eq (Set.ncard_singleton (2 : ℕ)))
  refine Set.ncard_le_ncard ?_ (Set.finite_singleton _)
  rintro p ⟨hp, _, he, hroot⟩
  by_contra hn
  have h2 : p ≠ 2 := hn
  have two : Fact p.Prime := ⟨hp⟩
  have ho := hp.odd_of_ne_two h2
  have hj := (symbol_on_progression hc hd hm ho he).trans hk
  have hsq := ZMod.isSquare_of_jacobiSym_eq_one hj
  refine square_excluded ho ?_ hroot
  rw [Int.cast_mul, Int.cast_pow]
  exact (IsSquare.sq _).mul hsq

/-- The full zero-density branch of the conjecture, without any analytic hypothesis. -/
theorem square_limit {c : ℤ} (b : ℕ) {n m : ℕ} (hc : c ≠ 1)
    (hd : (if c % 4 = 1 then c else 4*c) ∣ (n : ℤ))
    (hm : Nat.Coprime m n) (hk : kronecker c m = 1) :
    Tendsto (fun x : ℕ => (primeCount ((b : ℤ)^2 * c) n m x : ℝ) / Nat.primeCounting x)
      atTop (𝓝 0) := by
  have ht : Tendsto (fun x : ℕ => (1 : ℝ) / Nat.primeCounting x) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat.comp Nat.tendsto_primeCounting
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
  · intro x
    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  · intro x
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    simpa only [Nat.cast_one] using (Nat.cast_le (α := ℝ)).mpr (count_le_one b hc hd hm hk x)

#print axioms square_limit
#print axioms count_le_one
#print axioms symbol_on_progression

/-- The local factor after extracting the totient of the progression modulus. -/
theorem progression_factor (q u : ℝ) (hq : 2 ≤ q) :
    (1 - u / q) / (1 - 1 / (q * (q - 1))) / (q - 1) =
      (q - u) / (q ^ 2 - q - 1) := by
  have hq0 : 0 < q := by linarith
  have hq1 : 0 < q - 1 := by linarith
  have hd : 0 < q ^ 2 - q - 1 := by nlinarith
  have hc : 0 < 1 - 1 / (q * (q - 1)) := sub_pos.mpr
    ((div_lt_one (by positivity : 0 < q * (q - 1))).mpr (by nlinarith))
  field_simp

#print axioms progression_factor

/-- Both character values, for every admissible modulus and residue. -/
theorem solution :
    ∀ (c : ℤ) (b n m : ℕ),
      Squarefree c → c ≠ 1 → 0 < b → 0 < n →
      (if c % 4 = 1 then c else 4 * c) ∣ (n : ℤ) →
      Nat.Coprime m n →
      let g : ℤ := (b : ℤ) ^ 2 * c
      g ≠ -1 → (¬ ∃ (d : ℤ) (k : ℕ), 1 < k ∧ g = d ^ k) →
      (kronecker c m = -1 →
        Tendsto (fun x : ℕ => (primeCount g n m x : ℝ) / Nat.primeCounting x)
          atTop (𝓝 ((2 * (weight n m : ℝ) / normalizer n) * artinConstant))) ∧
      (kronecker c m = 1 →
        Tendsto (fun x : ℕ => (primeCount g n m x : ℝ) / Nat.primeCounting x)
          atTop (𝓝 0)) := by
  intro c b n m _ hc _ hn hd hm g hne hp
  refine ⟨fun hk => ?_, square_limit b hc hd hm⟩
  exact negative_limit hp hne hn hm (b := b) (c := c) rfl
    (fun _ ho he => (symbol_on_progression hc hd hm ho he).trans hk) (kummer g)

#print axioms solution

end
end NumberTheory.PrimitiveRoots.Progressions
