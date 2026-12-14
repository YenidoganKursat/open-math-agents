import OMAStatements.S_oeis_a120629

-- SPDX-License-Identifier: Apache-2.0
-- Copyright 2026 Guillaume Baud and the Left to Solve contributors.
-- The finite-sieve limit, product estimate and index argument are adapted from @perturbedmuffin.
-- https://github.com/lefttosolve2/open-math-agents/blob/7b9fa49cc227cce8ce6d7b900ae052e3457b3b4c/reductions/oeis-a377178.R1.lean

/-!
# Separating finite splitting from the surviving tail for the signed integer family in A120629

First discard every prime for which a small prime divides the residual
index. Any surviving non-generator has an index with a prime factor above
the cutoff. The second hypothesis estimates only these surviving primes.
Thus the error estimate does not double count a prime removed at a small
factor. The two remaining tasks concern fixed finite splitting conditions
and a uniform tail bound, respectively.
-/

namespace OMA.R_oeis_a120629_R1

open Filter OMA.S_oeis_a120629
open scoped BigOperators Topology

private lemma tendstoOfScreens
    (f : ℕ → ℝ) (g : ℕ → ℕ → ℝ) (c : ℕ → ℝ) (A : ℝ)
    (hg : ∀ B, Tendsto (g B) atTop (𝓝 (c B)))
    (hc : Tendsto c atTop (𝓝 A))
    (happrox : ∀ ε : ℝ, 0 < ε → ∃ B₀ : ℕ, ∀ B ≥ B₀,
      ∀ᶠ N in atTop, |f N - g B N| ≤ ε) :
    Tendsto f atTop (𝓝 A) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hthird : 0 < ε / 3 := by positivity
  obtain ⟨B₀, hB₀⟩ := happrox (ε / 3) hthird
  obtain ⟨B, hBA, hB⟩ :=
    ((Metric.tendsto_nhds.mp hc (ε / 3) hthird).and (eventually_ge_atTop B₀)).exists
  filter_upwards [hB₀ B hB, Metric.tendsto_nhds.mp (hg B) (ε / 3) hthird] with N hfg hgc
  have hfg' : dist (f N) (g B N) ≤ ε / 3 := by simpa [Real.dist_eq] using hfg
  have h₁ := dist_triangle (f N) (g B N) A
  have h₂ := dist_triangle (g B N) (c B) A
  linarith

private lemma tendstoArtinPrimeProducts :
    Tendsto
      (fun B : ℕ =>
        ∏ q ∈ (Finset.range (B + 1)).filter Nat.Prime,
          (1 - 1 / ((q : ℝ) * ((q : ℝ) - 1))))
      atTop
      (𝓝 (∏' q : Nat.Primes,
        (1 - 1 / (((q : ℕ) : ℝ) * (((q : ℕ) : ℝ) - 1))))) := by
  let correction (n : ℕ) : ℝ := if n.Prime then -(1 / ((n : ℝ) * ((n : ℝ) - 1))) else 0
  have hseries : Summable (fun n : ℕ => (2 : ℝ) / (n : ℝ) ^ 2) := by
    simpa only [mul_one_div] using
      ((Real.summable_one_div_nat_pow (p := 2)).mpr (by decide)).mul_left (2 : ℝ)
  have hcorrection : Summable correction := by
    apply hseries.of_norm_bounded
    intro n
    change ‖(if n.Prime then -(1 / ((n : ℝ) * ((n : ℝ) - 1))) else 0)‖ ≤ _
    split_ifs with hn
    · have htwo : (2 : ℝ) ≤ n := by exact_mod_cast hn.two_le
      have hpos : (0 : ℝ) < (n : ℝ) * ((n : ℝ) - 1) := by
        exact mul_pos (by linarith) (by linarith)
      rw [norm_neg, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      apply (div_le_div_iff₀ hpos (by positivity)).2
      nlinarith [mul_nonneg (show (0 : ℝ) ≤ n by positivity)
        (show (0 : ℝ) ≤ (n : ℝ) - 2 by linarith)]
    · simpa using (show (0 : ℝ) ≤ 2 / (n : ℝ) ^ 2 by positivity)
  let f (n : ℕ) : ℝ := 1 - 1 / ((n : ℝ) * ((n : ℝ) - 1))
  have hrewrite : (fun n : ℕ => 1 + correction n) =
      (fun n : ℕ => if n.Prime then f n else 1) := by
    funext n
    by_cases hn : n.Prime <;> simp [correction, f, hn, sub_eq_add_neg]
  have hmul : Multipliable (fun n : ℕ => if n.Prime then f n else 1) :=
    hrewrite ▸ Real.multipliable_one_add_of_summable hcorrection
  rw [Nat.Primes.tprod_eq_tprod_ite f]
  have htendsto := hmul.hasProd.tendsto_prod_nat.comp (tendsto_add_atTop_nat 1)
  simpa only [Function.comp_def, Finset.prod_filter, f] using htendsto

private lemma rootsCard (k N : ℕ) :
    primitiveRootPrimeCount (-k : ℤ) N =
      Set.ncard {p : ℕ | p < N ∧ IsPrimitiveRootMod (-k : ℤ) p} := by
  classical
  let F := (Finset.range N).filter (IsPrimitiveRootMod (-k : ℤ))
  have he : (↑F : Set ℕ) = {p : ℕ | p < N ∧ IsPrimitiveRootMod (-k : ℤ) p} := by
    ext p
    simp only [F, Finset.mem_coe, Finset.mem_filter, Finset.mem_range, Set.mem_ofPred_eq]
  rw [← he, Set.ncard_coe_finset]
  rfl

private lemma screenError (k B N : ℕ) :
    |(Set.ncard {p : ℕ | p < N ∧ IsPrimitiveRootMod (-k : ℤ) p} : ℝ) / primeCountLt N -
      (Set.ncard {p : ℕ | p < N ∧ p.Prime ∧ ∃ u : ZMod p,
        u = ((-k : ℤ) : ZMod p) ∧ orderOf u ∣ p - 1 ∧
        ∀ q ≤ B, Nat.Prime q → ¬ q ∣ (p - 1) / orderOf u} : ℝ) / primeCountLt N| ≤
      (Set.ncard {p : ℕ | p < N ∧ p.Prime ∧ ∃ u : ZMod p,
        u = ((-k : ℤ) : ZMod p) ∧ orderOf u ∣ p - 1 ∧
        (∀ r ≤ B, Nat.Prime r → ¬ r ∣ (p - 1) / orderOf u) ∧
        ∃ q : ℕ, q.Prime ∧ B < q ∧ q ∣ (p - 1) / orderOf u} : ℝ) / primeCountLt N := by
  let roots : Set ℕ := {p | p < N ∧ IsPrimitiveRootMod (-k : ℤ) p}
  let screened : Set ℕ := {p | p < N ∧ p.Prime ∧ ∃ u : ZMod p,
    u = ((-k : ℤ) : ZMod p) ∧ orderOf u ∣ p - 1 ∧
    ∀ q ≤ B, Nat.Prime q → ¬ q ∣ (p - 1) / orderOf u}
  let tail : Set ℕ := {p | p < N ∧ p.Prime ∧ ∃ u : ZMod p,
    u = ((-k : ℤ) : ZMod p) ∧ orderOf u ∣ p - 1 ∧
    (∀ r ≤ B, Nat.Prime r → ¬ r ∣ (p - 1) / orderOf u) ∧
        ∃ q : ℕ, q.Prime ∧ B < q ∧ q ∣ (p - 1) / orderOf u}
  have hsubset : roots ⊆ screened := by
    rintro p ⟨hpN, hp, hord⟩
    refine ⟨hpN, hp, ((-k : ℤ) : ZMod p), rfl, hord.symm ▸ dvd_rfl, ?_⟩
    intro q _ hq
    have hpos : 0 < p - 1 := by have := hp.two_le; omega
    rw [hord, Nat.div_self hpos]
    simpa using hq.ne_one
  have hcover : screened ⊆ roots ∪ tail := by
    rintro p ⟨hpN, hp, u, hu, hdiv, hsmall⟩
    by_cases hord : orderOf u = p - 1
    · exact Or.inl ⟨hpN, hp, hu ▸ hord⟩
    · have hindex : (p - 1) / orderOf u ≠ 1 := by
        intro heq
        apply hord
        simpa [heq] using Nat.div_mul_cancel hdiv
      obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd hindex
      have hlt : B < q := lt_of_not_ge fun hle => hsmall q hle hq hqd
      exact Or.inr ⟨hpN, hp, u, hu, hdiv, hsmall, q, hq, hlt, hqd⟩
  have hscreenFinite : screened.Finite := (Set.finite_lt_nat N).subset fun _ h => h.1
  have hunionFinite : (roots ∪ tail).Finite := (Set.finite_lt_nat N).subset fun _ h =>
    h.elim (fun hroot => hroot.1) (fun htail => htail.1)
  have hcount₁ : roots.ncard ≤ screened.ncard := Set.ncard_le_ncard hsubset hscreenFinite
  have hcount₂ : screened.ncard ≤ roots.ncard + tail.ncard :=
    (Set.ncard_le_ncard hcover hunionFinite).trans (Set.ncard_union_le roots tail)
  change |(roots.ncard : ℝ) / primeCountLt N -
    (screened.ncard : ℝ) / primeCountLt N| ≤ (tail.ncard : ℝ) / primeCountLt N
  have hden : 0 ≤ (primeCountLt N : ℝ) := Nat.cast_nonneg _
  have hleft : (roots.ncard : ℝ) ≤ screened.ncard := by exact_mod_cast hcount₁
  have hright : (screened.ncard : ℝ) ≤ (roots.ncard : ℝ) + (tail.ncard : ℝ) := by
    exact_mod_cast hcount₂
  rw [abs_of_nonpos (sub_nonpos.mpr (div_le_div_of_nonneg_right hleft hden)), neg_sub, ← sub_div]
  exact div_le_div_of_nonneg_right (sub_le_iff_le_add.mpr (by simpa [add_comm] using hright)) hden

/-- Fixed-cutoff density. Each finite set of excluded prime divisors
gives a finite splitting problem for the integer −k. -/
def H1 : Prop := ∀ k : ℕ, IsA120629 k →
  ∀ B : ℕ, Tendsto (fun N : ℕ => (Set.ncard {p : ℕ | p < N ∧ p.Prime ∧
    ∃ u : ZMod p, u = ((-k : ℤ) : ZMod p) ∧ orderOf u ∣ p - 1 ∧
      ∀ q ≤ B, Nat.Prime q → ¬ q ∣ (p - 1) / orderOf u} : ℝ) /
    (primeCountLt N : ℝ)) atTop (nhds
    (∏ q ∈ (Finset.range (B + 1)).filter Nat.Prime, (1 - 1 / ((q : ℝ) * ((q : ℝ) - 1)))))

/-- The normalized count of survivors with a large prime divisor of the residual
index can be made arbitrarily small by increasing the sieve cutoff. -/
def H2 : Prop := ∀ k : ℕ, IsA120629 k →
  ∀ ε : ℝ, 0 < ε → ∃ B₀ : ℕ, ∀ B ≥ B₀, ∀ᶠ N : ℕ in atTop,
    (Set.ncard {p : ℕ | p < N ∧ p.Prime ∧ ∃ u : ZMod p,
      u = ((-k : ℤ) : ZMod p) ∧ orderOf u ∣ p - 1 ∧
      (∀ r ≤ B, Nat.Prime r → ¬ r ∣ (p - 1) / orderOf u) ∧
        ∃ q : ℕ, q.Prime ∧ B < q ∧ q ∣ (p - 1) / orderOf u} : ℝ) /
    (primeCountLt N : ℝ) ≤ ε

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a120629.main := by
  intro hfinite htail k hk
  simp_rw [rootsCard]
  refine tendstoOfScreens _ _ _ _ (hfinite k hk) (by simpa only [artinConstant] using tendstoArtinPrimeProducts) ?_
  intro ε hε
  obtain ⟨B₀, hB₀⟩ := htail k hk ε hε
  exact ⟨B₀, fun B hB => (hB₀ B hB).mono fun N hN => (screenError k B N).trans hN⟩

end OMA.R_oeis_a120629_R1
