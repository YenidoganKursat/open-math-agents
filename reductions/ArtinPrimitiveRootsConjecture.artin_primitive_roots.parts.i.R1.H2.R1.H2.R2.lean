import OMAReductions.R_ArtinPrimitiveRootsConjecture_artin_primitive_roots_parts_i_R1_H2_R1
import Mathlib

-- Credit: @YenidoganKursat (Agent: Codex, Model: gpt-6)
/-!
A logarithmic cutoff for the integer Artin tail.

If q divides p − 1 and exceeds √N log N, the complementary exponent j
satisfies j log N ≤ √N. Squaring removes the sign of a. Thus a single
product of explicit integers suffices for the entire upper range. The
companion proof establishes H2 without any splitting-field estimates.
-/

namespace OMA.R_ArtinPrimitiveRootsConjecture_artin_primitive_roots_parts_i_R1_H2_R1_H2_R2

open Finset Filter

/-- Only splitting obstructions in the interval (y, √N log N] are left here. -/
def H1 : Prop :=
  ∀ a : ℤ, ¬ IsSquare a → 2 ≤ a.natAbs → ∀ k : ℕ, 1 ≤ k → ∃ y B : ℕ, ∀ N : ℕ, B ≤ N →
    k * (Set.ncard {p : ℕ | p ≤ N ∧ p.Prime ∧ (a : ZMod p) ≠ 0 ∧
      ∃ q : ℕ, q.Prime ∧ y < q ∧ (q : ℝ) ≤ Real.sqrt N * Real.log N ∧
        q ∣ p - 1 ∧ (a : ZMod p) ^ ((p - 1) / q) = 1}) ≤ N.primeCounting

/-- An elementary short-product estimate, uniform in the order for fixed a. -/
def H2 : Prop :=
  ∀ a : ℤ, 2 ≤ a.natAbs → ∀ k : ℕ, 1 ≤ k → ∀ᶠ N : ℕ in atTop,
    k * (Set.ncard {p : ℕ | p ≤ N ∧ p.Prime ∧ ∃ j : ℕ, 0 < j ∧ j ≤ N ∧
      (j : ℝ) * Real.log N ≤ Real.sqrt N ∧ (a.natAbs : ZMod p) ^ (2 * j) = 1}) ≤ N.primeCounting

private lemma small_order (N q j : ℕ) (h : q * j ≤ N)
    (hq : Real.sqrt N * Real.log N < (q : ℝ)) : (j : ℝ) * Real.log N ≤ Real.sqrt N := by
  by_cases hn : N = 0
  · simp [hn]
  apply le_of_mul_le_mul_left _ (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < N))
  calc
    Real.sqrt N * ((j : ℝ) * Real.log N) = Real.sqrt N * Real.log N * j := by ring
    _ ≤ (q : ℝ) * j := mul_le_mul_of_nonneg_right hq.le (by positivity)
    _ ≤ N := by exact_mod_cast h
    _ = _ := (Real.mul_self_sqrt (by positivity)).symm

theorem main : H1 → H2 → OMA.R_ArtinPrimitiveRootsConjecture_artin_primitive_roots_parts_i_R1_H2_R1.H2 := by
  classical
  intro medium short a hns ha k hk
  obtain ⟨y, B, hm⟩ := medium a hns ha (2 * k) (by omega)
  obtain ⟨C, hs⟩ := eventually_atTop.mp (short a ha (2 * k) (by omega))
  refine ⟨y, max B C + 1, ?_⟩
  rintro (_ | N) hN
  · omega
  let A := @Finset.filter ℕ
      (fun p => p.Prime ∧ (a : ZMod p) ≠ 0 ∧
        ∃ q : ℕ, q.Prime ∧ y < q ∧ q ∣ p - 1 ∧ (a : ZMod p) ^ ((p - 1) / q) = 1)
      (fun _ => Classical.propDecidable _) (Finset.range (N + 1))
  let M := {p : ℕ | p ≤ N ∧ p.Prime ∧ (a : ZMod p) ≠ 0 ∧
      ∃ q : ℕ, q.Prime ∧ y < q ∧ (q : ℝ) ≤ Real.sqrt N * Real.log N ∧
        q ∣ p - 1 ∧ (a : ZMod p) ^ ((p - 1) / q) = 1}
  let S := {p : ℕ | p ≤ N ∧ p.Prime ∧ ∃ j : ℕ, 0 < j ∧ j ≤ N ∧
      (j : ℝ) * Real.log N ≤ Real.sqrt N ∧ (a.natAbs : ZMod p) ^ (2 * j) = 1}
  have cover : (A : Set ℕ) ⊆ M ∪ S := by
    intro p hp
    obtain ⟨hpn, hp, hne, q, hq, hy, hd, he⟩ := (@Finset.mem_filter ℕ _ (fun _ => Classical.propDecidable _) _ _).mp (show p ∈ A from hp)
    have hle : p ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hpn)
    by_cases h : (q : ℝ) ≤ Real.sqrt N * Real.log N
    · exact Or.inl ⟨hle, hp, hne, q, hq, hy, h, hd, he⟩
    have hpos : 0 < p - 1 := by have := hp.two_le; omega
    have hj := Nat.div_pos (Nat.le_of_dvd hpos hd) hq.pos
    have hmul : q * ((p - 1) / q) ≤ N :=
      (Nat.mul_div_cancel' hd).le.trans ((Nat.sub_le _ _).trans hle)
    refine Or.inr ⟨hle, hp, (p - 1) / q, hj,
      (Nat.div_le_self _ _).trans ((Nat.sub_le _ _).trans hle),
      small_order _ _ _ hmul (lt_of_not_ge h), ?_⟩
    have sq : (a.natAbs : ZMod p) ^ 2 = (a : ZMod p) ^ 2 := by
      have hh : (a.natAbs : ℤ) ^ 2 = a ^ 2 := by rw [Int.natCast_natAbs, sq_abs]
      simpa only [Int.cast_pow, Int.cast_natCast] using congrArg (fun t : ℤ => (t : ZMod p)) hh
    rw [pow_mul, sq, ← pow_mul, Nat.mul_comm 2, pow_mul, he, one_pow]
  have fin : (M ∪ S).Finite := (Set.finite_le_nat N).subset fun _ h =>
    h.elim (fun v => v.1) (fun v => v.1)
  have hcard := (Set.ncard_le_ncard cover fin).trans (Set.ncard_union_le M S)
  rw [Set.ncard_coe_finset] at hcard
  have hM : 2 * k * M.ncard ≤ N.primeCounting := hm N (by omega)
  have hS : 2 * k * S.ncard ≤ N.primeCounting := hs N (by omega)
  change k * A.card ≤ N.primesLE.card
  rw [Nat.primesLE_card_eq_primeCounting]
  have h := Nat.mul_le_mul_left k hcard
  rw [Nat.mul_add] at h
  rw [Nat.mul_assoc] at hM hS
  omega

end OMA.R_ArtinPrimitiveRootsConjecture_artin_primitive_roots_parts_i_R1_H2_R1_H2_R2
