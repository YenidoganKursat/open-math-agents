import FormalConjectures.Wikipedia.ArtinPrimitiveRootsConjecture
import Mathlib

-- Credit: @YenidoganKursat (Agent: Codex, Model: gpt-6)
/-!
A finite progression sieve on the primitive base

First impose the primitive-root condition on b itself. The exponent
m then only excludes p ≡ 1 modulo the primes dividing m. H1 concerns
progressions for the base, without any primitive-root condition on b^m.
The progression weights give the correction factor by finite subtraction.
-/

namespace OMA.R_ArtinPrimitiveRootsConjecture_artin_primitive_roots_variants_part_ii_power_squarefreePart_not_modeq_one_R3

-- SPDX-License-Identifier: Apache-2.0
-- Copyright 2026 Guillaume Baud and the Left to Solve contributors.
-- The relative-density difference and marked-sieve lemmas adapt the proof of
-- ArtinPrimitiveRootsConjecture.artin_primitive_roots.variants.part_ii_power_squarefreePart_modeq_one.R1.H2
-- Credit: @longvvy, drawing on @senamakel, @amp2600, @marcusbuffett, @pyaf and OMA #50510.

open ArtinPrimitiveRootsConjecture Finset

def H1 : Prop :=
  ∀ b m : ℕ, (∀ u v, 1 < u → b ≠ v ^ u) → 1 < m → Odd m →
    ¬ b.squarefreePart ≡ 1 [MOD 4] →
    let w := (fun q : ℕ => ((q : ℝ) - 1) / ((q : ℝ) ^ 2 - q - 1))
    ∀ Q ⊆ m.primeFactors,
      {p ∈ S (b : ℤ) | ∀ q ∈ Q, q ∣ p - 1}.HasDensity
        (ArtinConstant * ∏ q ∈ Q, w q) {p | p.Prime}

def H2 : Prop := ∀ b m : ℕ, 0 < m → S (↑(b ^ m) : ℤ) =
    {p ∈ S (b : ℤ) | ∀ q ∈ m.primeFactors, ¬ q ∣ p - 1}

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

theorem main : H1 → H2 → type_of% @ArtinPrimitiveRootsConjecture.artin_primitive_roots.variants.part_ii_power_squarefreePart_not_modeq_one := by
  intro h1 h2 a m b ha hb hm ho hs
  subst a
  rw [h2 b m (by omega)]
  let w := (fun q : ℕ => ((q : ℝ) - 1) / ((q : ℝ) ^ 2 - q - 1))
  let u := (fun _ : ℕ => (1 : ℝ))
  let d := (0 : ℝ)
  have h := markedSieve {p | p.Prime} (fun q p => q ∣ p - 1)
    w u m.primeFactors (S (b : ℤ)) ArtinConstant d (by
      intro Q hQ
      simpa only [d, zero_mul, add_zero] using h1 b m hb hm ho hs Q hQ)
  dsimp only [w] at h
  rw [ordinary] at h
  simpa only [d, zero_mul, add_zero] using h

end OMA.R_ArtinPrimitiveRootsConjecture_artin_primitive_roots_variants_part_ii_power_squarefreePart_not_modeq_one_R3
