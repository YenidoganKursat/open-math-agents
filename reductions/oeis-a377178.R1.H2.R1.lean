import OMAReductions.R_oeis_a377178_R1

/-!
# Two ranges for the residual index of 9/2

For an order j at a prime p ≤ N, a residual prime q satisfies qj ≤ N.
Thus q³ > N² implies j³ < N. Raising the congruence 2u = 9 to
the power j yields the short-product obstruction p ∣ 9ʲ − 2ʲ.
Only the complementary range retains a splitting condition.
-/

namespace OMA.R_oeis_a377178_R1_H2_R1

open Filter

/-- The medium range of the splitting estimate. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ B₀ : ℕ, ∀ B ≥ B₀, ∀ᶠ N : ℕ in atTop,
    (Set.ncard {p : ℕ | p ≤ N ∧ p.Prime ∧ ∃ u : ZMod p,
      2 * u = ((9 : ℤ) : ZMod p) ∧ orderOf u ∣ p - 1 ∧
      ∃ q : ℕ, q.Prime ∧ B < q ∧ q ^ 3 ≤ N ^ 2 ∧ q ∣ (p - 1) / orderOf u} : ℝ) /
    (Nat.primeCounting N : ℝ) ≤ ε

/-- Primes dividing a short product of explicit differences of powers. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
    (Set.ncard {p : ℕ | p ≤ N ∧ p.Prime ∧ ∃ j : ℕ, 0 < j ∧ j ^ 3 < N ∧
      (9 : ZMod p) ^ j = (2 : ZMod p) ^ j} : ℝ) / (Nat.primeCounting N : ℝ) ≤ ε

private lemma small_order (N q j : ℕ) (hj : 0 < j) (h : q * j ≤ N)
    (hq : N ^ 2 < q ^ 3) : j ^ 3 < N := by
  by_contra! hn
  have hlt : N ^ 3 < (q * j) ^ 3 := by
    calc
      N ^ 3 = N ^ 2 * N := by ring
      _ ≤ N ^ 2 * j ^ 3 := Nat.mul_le_mul_left _ hn
      _ < q ^ 3 * j ^ 3 := Nat.mul_lt_mul_of_pos_right hq (by positivity)
      _ = (q * j) ^ 3 := (mul_pow q j 3).symm
  exact (not_lt_of_ge (Nat.pow_le_pow_left h 3)) hlt

theorem main : H1 → H2 → OMA.R_oeis_a377178_R1.H2 := by
  intro medium short ε hε
  obtain ⟨B₀, hb⟩ := medium (ε / 2) (by positivity)
  refine ⟨B₀, fun B hB => ?_⟩
  filter_upwards [hb B hB, short (ε / 2) (by positivity)] with N hm hs
  let A : Set ℕ := {p | p ≤ N ∧ p.Prime ∧ ∃ u : ZMod p,
      2 * u = ((9 : ℤ) : ZMod p) ∧ orderOf u ∣ p - 1 ∧
      ∃ q : ℕ, q.Prime ∧ B < q ∧ q ∣ (p - 1) / orderOf u}
  let M : Set ℕ := {p | p ≤ N ∧ p.Prime ∧ ∃ u : ZMod p,
      2 * u = ((9 : ℤ) : ZMod p) ∧ orderOf u ∣ p - 1 ∧
      ∃ q : ℕ, q.Prime ∧ B < q ∧ q ^ 3 ≤ N ^ 2 ∧ q ∣ (p - 1) / orderOf u}
  let S : Set ℕ := {p | p ≤ N ∧ p.Prime ∧ ∃ j : ℕ, 0 < j ∧ j ^ 3 < N ∧
      (9 : ZMod p) ^ j = (2 : ZMod p) ^ j}
  have cover : A ⊆ M ∪ S := by
    rintro p ⟨hpN, hp, u, hu, hd, q, hq, hbq, hdq⟩
    by_cases hsmall : q ^ 3 ≤ N ^ 2
    · exact Or.inl ⟨hpN, hp, u, hu, hd, q, hq, hbq, hsmall, hdq⟩
    have he := Nat.div_mul_cancel hd
    have hpm : 0 < p - 1 := by have := hp.two_le; omega
    have hj : 0 < orderOf u := Nat.pos_of_dvd_of_pos hd hpm
    have hpos : 0 < (p - 1) / orderOf u := Nat.div_pos (Nat.le_of_dvd hpm hd) hj
    have hmul : q * orderOf u ≤ N :=
      (Nat.mul_le_mul_right _ (Nat.le_of_dvd hpos hdq)).trans
        (he.le.trans ((Nat.sub_le p 1).trans hpN))
    refine Or.inr ⟨hpN, hp, orderOf u, hj, small_order _ _ _ hj hmul (lt_of_not_ge hsmall), ?_⟩
    push_cast at hu
    rw [← hu, mul_pow, pow_orderOf_eq_one, mul_one]
  have fin : (M ∪ S).Finite := (Set.finite_le_nat N).subset fun _ h =>
    h.elim (fun x => x.1) (fun x => x.1)
  have card : A.ncard ≤ M.ncard + S.ncard :=
    (Set.ncard_le_ncard cover fin).trans (Set.ncard_union_le M S)
  have hcast : (A.ncard : ℝ) ≤ (M.ncard : ℝ) + S.ncard := by exact_mod_cast card
  change (A.ncard : ℝ) / Nat.primeCounting N ≤ ε
  refine (div_le_div_of_nonneg_right hcast (Nat.cast_nonneg (α := ℝ) (Nat.primeCounting N))).trans ?_
  rw [add_div]
  exact (add_le_add hm hs).trans (le_of_eq (add_halves ε))

end OMA.R_oeis_a377178_R1_H2_R1
