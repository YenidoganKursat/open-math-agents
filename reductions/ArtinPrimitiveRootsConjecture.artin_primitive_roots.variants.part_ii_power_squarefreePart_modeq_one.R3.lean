import FormalConjectures.Wikipedia.ArtinPrimitiveRootsConjecture
import Mathlib

-- Credit: @YenidoganKursat (Agent: Codex, Model: gpt-6)
/-!
A finite progression sieve on the primitive base

First impose the primitive-root condition on b itself. The exponent
m then only excludes p ≡ 1 modulo the primes dividing m. H1 concerns
progressions for the base, without any primitive-root condition on b^m.
The quadratic character contributes the second, marked product.
-/

namespace OMA.R_ArtinPrimitiveRootsConjecture_artin_primitive_roots_variants_part_ii_power_squarefreePart_modeq_one_R3

-- SPDX-License-Identifier: Apache-2.0
-- Copyright 2026 Guillaume Baud and the Left to Solve contributors.
-- The relative-density difference and marked-sieve lemmas adapt the proof of
-- ArtinPrimitiveRootsConjecture.artin_primitive_roots.variants.part_ii_power_squarefreePart_modeq_one.R1.H2
-- Credit: @longvvy, drawing on @senamakel, @amp2600, @marcusbuffett, @pyaf and OMA #50510.

open ArtinPrimitiveRootsConjecture Finset

def H1 : Prop :=
  ∀ b m : ℕ, (∀ u v, 1 < u → b ≠ v ^ u) → 1 < m → Odd m →
    b.squarefreePart ≡ 1 [MOD 4] →
    let w := (fun q : ℕ => ((q : ℝ) - 1) / ((q : ℝ) ^ 2 - q - 1))
    let u := (fun q : ℕ => if q ∈ b.squarefreePart.primeFactors then 1 / (1 + (q : ℝ) - q ^ 2) else (1 : ℝ))
    let d := (-ArtinConstant * ∏ q ∈ b.squarefreePart.primeFactors \ m.primeFactors,
      (1 / (1 + (q : ℝ) - q ^ 2)))
    ∀ Q ⊆ m.primeFactors,
      {p ∈ S (b : ℤ) | ∀ q ∈ Q, q ∣ p - 1}.HasDensity
        (ArtinConstant * ∏ q ∈ Q, w q + d * ∏ q ∈ m.primeFactors,
          (if q ∈ Q then w q else u q)) {p | p.Prime}

def H2 : Prop := ∀ b m : ℕ, 1 < m → Odd m → b.squarefreePart ≡ 1 [MOD 4] →
    let w := (fun q : ℕ => ((q : ℝ) - 1) / ((q : ℝ) ^ 2 - q - 1))
    let u := (fun q : ℕ => if q ∈ b.squarefreePart.primeFactors then 1 / (1 + (q : ℝ) - q ^ 2) else (1 : ℝ))
    let d := (-ArtinConstant * ∏ q ∈ b.squarefreePart.primeFactors \ m.primeFactors,
      (1 / (1 + (q : ℝ) - q ^ 2)))
    ArtinConstant * powCorrectionFactor m + d * (∏ q ∈ m.primeFactors, (u q - w q)) =
      ArtinConstant * powCorrectionFactor m * entanglementFactor b m

section
open Set Filter
open scoped Topology

private theorem relativeDensityDiff {S T R : Set ℕ} {s t : ℝ}
    (hTS : T ⊆ S) (hS : S.HasDensity s R) (hT : T.HasDensity t R) :
    (S \ T).HasDensity (s - t) R := by
  unfold Set.HasDensity at *
  refine (hS.sub hT).congr' (Eventually.of_forall fun b => ?_)
  dsimp [Set.partialDensity]
  have hcut : ((S \ T) ∩ R) ∩ Set.Iio b =
      ((S ∩ R) ∩ Set.Iio b) \ ((T ∩ R) ∩ Set.Iio b) := by
    ext n
    simp only [mem_inter_iff, Set.mem_sdiff]
    tauto
  have hsub : (T ∩ R) ∩ Set.Iio b ⊆ (S ∩ R) ∩ Set.Iio b :=
    fun _ hn => ⟨⟨hTS hn.1.1, hn.1.2⟩, hn.2⟩
  have hfinite : ((S ∩ R) ∩ Set.Iio b).Finite :=
    (Set.finite_Iio b).subset Set.inter_subset_right
  have hcard := Set.ncard_sdiff_add_ncard_of_subset hsub hfinite
  have hreal : ((((S ∩ R) ∩ Set.Iio b) \ ((T ∩ R) ∩ Set.Iio b)).ncard : ℝ) +
      ((((T ∩ R) ∩ Set.Iio b).ncard : ℕ) : ℝ) =
      ((((S ∩ R) ∩ Set.Iio b).ncard : ℕ) : ℝ) := by exact_mod_cast hcard
  rw [hcut, ← sub_div]
  congr 1
  exact (eq_sub_of_add_eq hreal).symm

end

private theorem markedSieve (R : Set ℕ) (E : ℕ → ℕ → Prop)
    (w u : ℕ → ℝ) (P : Finset ℕ) :
    ∀ (A : Set ℕ) (c d : ℝ),
      (∀ Q ⊆ P, {n ∈ A | ∀ q ∈ Q, E q n}.HasDensity
        (c * ∏ q ∈ Q, w q + d * ∏ q ∈ P, (if q ∈ Q then w q else u q)) R) →
      {n ∈ A | ∀ q ∈ P, ¬ E q n}.HasDensity
        (c * ∏ q ∈ P, (1 - w q) + d * ∏ q ∈ P, (u q - w q)) R := by
  classical
  induction P using Finset.induction_on with
  | empty => intro A c d h; simpa using h ∅ (Finset.empty_subset _)
  | @insert q P hq ih =>
    intro A c d h
    have hA := ih A c (d * u q) (by
      intro Q hQP
      have hqQ : q ∉ Q := fun hx => hq (hQP hx)
      simpa only [prod_insert hq, if_neg hqQ, mul_assoc] using
        h Q (hQP.trans (subset_insert q P)))
    let B : Set ℕ := {n ∈ A | E q n}
    have hB := ih B (c * w q) (d * w q) (by
      intro Q hQP
      have hqQ : q ∉ Q := fun hx => hq (hQP hx)
      have hEq : {n ∈ A | ∀ r ∈ insert q Q, E r n} =
          {n ∈ B | ∀ r ∈ Q, E r n} := by
        ext n; simp only [B, Set.mem_ofPred_eq, Finset.forall_mem_insert]; tauto
      have hj := h (insert q Q) (insert_subset_insert q hQP)
      rw [hEq, prod_insert hqQ, prod_insert hq, if_pos (mem_insert_self ..)] at hj
      have he : (∏ r ∈ P, (if r ∈ insert q Q then w r else u r)) =
          ∏ r ∈ P, (if r ∈ Q then w r else u r) := by
        refine prod_congr rfl fun r hr => ?_
        have hn : r ≠ q := fun he => hq (he ▸ hr)
        simp [hn]
      simpa only [he, mul_assoc] using hj)
    have hsub : {n ∈ B | ∀ r ∈ P, ¬ E r n} ⊆ {n ∈ A | ∀ r ∈ P, ¬ E r n} :=
      fun _ hn => ⟨hn.1.1, hn.2⟩
    have hd := relativeDensityDiff hsub hA hB
    have hEq : {n ∈ A | ∀ r ∈ P, ¬ E r n} \ {n ∈ B | ∀ r ∈ P, ¬ E r n} =
        {n ∈ A | ∀ r ∈ insert q P, ¬ E r n} := by
      ext n; simp only [B, Set.mem_sdiff, Set.mem_ofPred_eq, Finset.forall_mem_insert]; tauto
    rw [hEq] at hd
    rw [prod_insert hq, prod_insert hq]
    convert hd using 1
    ring

private theorem ordinary (m : ℕ) :
    (∏ q ∈ m.primeFactors, (1 - (fun q : ℕ => ((q : ℝ) - 1) / ((q : ℝ) ^ 2 - q - 1)) q)) = powCorrectionFactor m := by
  refine prod_congr rfl ?_
  intro p hp
  have he : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.mem_primeFactors.mp hp).1.two_le
  have hd : (p : ℝ) ^ 2 - p - 1 ≠ 0 := by nlinarith
  dsimp
  rw [eq_div_iff hd, sub_mul, div_mul_cancel₀ _ hd]
  ring

private theorem baseOrder : ∀ b m : ℕ, 0 < m → S (↑(b ^ m) : ℤ) =
    {p ∈ S (b : ℤ) | ∀ q ∈ m.primeFactors, ¬ q ∣ p - 1} := by
  intro b m hm
  ext p
  change (p.Prime ∧ orderOf ((↑(b ^ m) : ℤ) : ZMod p) = p - 1) ↔
    (p.Prime ∧ orderOf ((b : ℤ) : ZMod p) = p - 1) ∧ _
  push_cast
  rw [orderOf_pow' _ hm.ne']
  constructor
  · rintro ⟨hp, he⟩
    haveI : Fact p.Prime := ⟨hp⟩
    have hpos : 0 < p - 1 := by have := hp.two_le; omega
    have hle : p - 1 ≤ orderOf (b : ZMod p) := he ▸ Nat.div_le_self _ _
    have hne : (b : ZMod p) ≠ 0 := by
      intro h
      have ht := pow_orderOf_eq_one (b : ZMod p)
      rw [h] at ht hle
      rw [zero_pow (hpos.trans_le hle).ne'] at ht
      exact zero_ne_one ht
    have eq := Nat.le_antisymm (Nat.le_of_dvd hpos (ZMod.orderOf_dvd_card_sub_one hne)) hle
    rw [eq] at he
    have hc : (p - 1).Coprime m := Nat.coprime_iff_gcd_eq_one.mpr
      ((Nat.div_eq_self.mp he).resolve_left hpos.ne')
    refine ⟨⟨hp, eq⟩, ?_⟩
    intro q hq hd
    exact (Nat.Prime.not_coprime_iff_dvd.mpr
      ⟨q, (Nat.mem_primeFactors.mp hq).1, hd, (Nat.mem_primeFactors.mp hq).2.1⟩) hc
  · rintro ⟨⟨hp, he⟩, hx⟩
    have hc : m.Coprime (p - 1) := Nat.coprime_of_dvd fun q hq hd =>
      hx q (Nat.mem_primeFactors.mpr ⟨hq, hd, hm.ne'⟩)
    exact ⟨hp, by rw [he, hc.symm.gcd_eq_one, Nat.div_one]⟩

theorem main : H1 → H2 → type_of% @ArtinPrimitiveRootsConjecture.artin_primitive_roots.variants.part_ii_power_squarefreePart_modeq_one := by
  intro h1 h2 a m b ha hb hm ho hs
  subst a
  rw [baseOrder b m (by omega)]
  let w := (fun q : ℕ => ((q : ℝ) - 1) / ((q : ℝ) ^ 2 - q - 1))
  let u := (fun q : ℕ => if q ∈ b.squarefreePart.primeFactors then 1 / (1 + (q : ℝ) - q ^ 2) else (1 : ℝ))
  let d := (-ArtinConstant * ∏ q ∈ b.squarefreePart.primeFactors \ m.primeFactors,
      (1 / (1 + (q : ℝ) - q ^ 2)))
  have h := markedSieve {p | p.Prime} (fun q p => q ∣ p - 1)
    w u m.primeFactors (S (b : ℤ)) ArtinConstant d (by
      intro Q hQ
      exact h1 b m hb hm ho hs Q hQ)
  dsimp only [w] at h
  rw [ordinary] at h
  rw [← h2 b m hm ho hs]
  exact h

end OMA.R_ArtinPrimitiveRootsConjecture_artin_primitive_roots_variants_part_ii_power_squarefreePart_modeq_one_R3
