import OMAReductions.R_oeis_a377178_R1

/-!
# Two ranges for the residual index of 9/2

For an order j at a prime p ≤ N, a residual prime q satisfies qj ≤ N.
Thus q > √N log N implies j log N ≤ √N. Raising the congruence 2u = 9 to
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
      ∃ q : ℕ, q.Prime ∧ B < q ∧ (q : ℝ) ≤ Real.sqrt N * Real.log N ∧ q ∣ (p - 1) / orderOf u} : ℝ) /
    (Nat.primeCounting N : ℝ) ≤ ε

/-- Primes dividing a short product of explicit differences of powers. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
    (Set.ncard {p : ℕ | p ≤ N ∧ p.Prime ∧ ∃ j : ℕ, 0 < j ∧ j ≤ N ∧ (j : ℝ) * Real.log N ≤ Real.sqrt N ∧
      (9 : ZMod p) ^ j = (2 : ZMod p) ^ j} : ℝ) / (Nat.primeCounting N : ℝ) ≤ ε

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
      ∃ q : ℕ, q.Prime ∧ B < q ∧ (q : ℝ) ≤ Real.sqrt N * Real.log N ∧ q ∣ (p - 1) / orderOf u}
  let S : Set ℕ := {p | p ≤ N ∧ p.Prime ∧ ∃ j : ℕ, 0 < j ∧ j ≤ N ∧ (j : ℝ) * Real.log N ≤ Real.sqrt N ∧
      (9 : ZMod p) ^ j = (2 : ZMod p) ^ j}
  have cover : A ⊆ M ∪ S := by
    rintro p ⟨hpN, hp, u, hu, hd, q, hq, hbq, hdq⟩
    by_cases hsmall : (q : ℝ) ≤ Real.sqrt N * Real.log N
    · exact Or.inl ⟨hpN, hp, u, hu, hd, q, hq, hbq, hsmall, hdq⟩
    have he := Nat.div_mul_cancel hd
    have hpm : 0 < p - 1 := by have := hp.two_le; omega
    have hj : 0 < orderOf u := Nat.pos_of_dvd_of_pos hd hpm
    have hpos : 0 < (p - 1) / orderOf u := Nat.div_pos (Nat.le_of_dvd hpm hd) hj
    have hmul : q * orderOf u ≤ N :=
      (Nat.mul_le_mul_right _ (Nat.le_of_dvd hpos hdq)).trans
        (he.le.trans ((Nat.sub_le p 1).trans hpN))
    refine Or.inr ⟨hpN, hp, orderOf u, hj, (Nat.le_of_dvd hpm hd).trans ((Nat.sub_le p 1).trans hpN),
      small_order _ _ _ hmul (lt_of_not_ge hsmall), ?_⟩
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
