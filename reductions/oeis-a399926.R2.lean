import OMAStatements.S_oeis_a399926

-- SPDX-License-Identifier: Apache-2.0
-- Copyright 2026 Guillaume Baud and the Left to Solve contributors.
-- The index-counting and product estimates are adapted from @perturbedmuffin.
-- https://github.com/lefttosolve2/open-math-agents/blob/7b9fa49cc227cce8ce6d7b900ae052e3457b3b4c/reductions/oeis-a377178.R1.lean
-- A different split in PR 231522 asks for the reciprocity step separately.

/-!
# Arithmetic progressions with a prescribed quadratic character

Prove the entire square branch by reciprocity, including the even part of
the progression representative. On the nonsquare branch, begin the sieve
at n so the cutoff contains every prime factor of the modulus. The two
inputs concern only a finite splitting density and the surviving tail.
-/

namespace OMA.R_oeis_a399926_R2

open OMA.S_oeis_a399926 Filter Topology
open scoped BigOperators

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
  · rw [if_pos h] at hd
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
  · rw [if_neg h] at hd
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

private lemma errorBound (g : ℤ) (n m B N : ℕ) :
    |(primeCount g n m N : ℝ) / Nat.primeCounting N -
      (Set.ncard {p : ℕ | p.Prime ∧ p ≤ N ∧ p ≡ m [MOD n] ∧
      orderOf (g : ZMod p) ∣ p - 1 ∧
      ∀ q ≤ B + n, Nat.Prime q → ¬ q ∣ (p - 1) / orderOf (g : ZMod p)} : ℝ) / Nat.primeCounting N| ≤
      (Set.ncard {p : ℕ | p.Prime ∧ p ≤ N ∧ p ≡ m [MOD n] ∧
      orderOf (g : ZMod p) ∣ p - 1 ∧
      (∀ q ≤ B + n, Nat.Prime q → ¬ q ∣ (p - 1) / orderOf (g : ZMod p)) ∧
      ∃ q : ℕ, q.Prime ∧ B + n < q ∧ q ∣ (p - 1) / orderOf (g : ZMod p)} : ℝ) / Nat.primeCounting N := by
  let roots : Set ℕ := {p | p.Prime ∧ p ≤ N ∧ p ≡ m [MOD n] ∧ IsPrimitiveRoot (g : ZMod p) (p - 1)}
  let screened : Set ℕ := {p : ℕ | p.Prime ∧ p ≤ N ∧ p ≡ m [MOD n] ∧
      orderOf (g : ZMod p) ∣ p - 1 ∧
      ∀ q ≤ B + n, Nat.Prime q → ¬ q ∣ (p - 1) / orderOf (g : ZMod p)}
  let tail : Set ℕ := {p : ℕ | p.Prime ∧ p ≤ N ∧ p ≡ m [MOD n] ∧
      orderOf (g : ZMod p) ∣ p - 1 ∧
      (∀ q ≤ B + n, Nat.Prime q → ¬ q ∣ (p - 1) / orderOf (g : ZMod p)) ∧
      ∃ q : ℕ, q.Prime ∧ B + n < q ∧ q ∣ (p - 1) / orderOf (g : ZMod p)}
  have hsubset : roots ⊆ screened := by
    rintro p ⟨hp, hpN, he, hr⟩
    refine ⟨hp, hpN, he, hr.eq_orderOf.symm.dvd, ?_⟩
    intro q _ hq
    have hpos : 0 < p - 1 := by have := hp.two_le; omega
    rw [← hr.eq_orderOf, Nat.div_self hpos]
    simpa using hq.ne_one
  have hcover : screened ⊆ roots ∪ tail := by
    rintro p ⟨hp, hpN, he, hd, hs⟩
    by_cases ho : orderOf (g : ZMod p) = p - 1
    · refine Or.inl ⟨hp, hpN, he, ?_⟩
      rw [← ho]
      exact IsPrimitiveRoot.orderOf _
    · have hi : (p - 1) / orderOf (g : ZMod p) ≠ 1 := by
        intro eq
        apply ho
        simpa [eq] using Nat.div_mul_cancel hd
      obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd hi
      have hlt : B + n < q := lt_of_not_ge fun hle => hs q hle hq hqd
      exact Or.inr ⟨hp, hpN, he, hd, hs, q, hq, hlt, hqd⟩
  have hscreenFinite : screened.Finite := (Set.finite_le_nat N).subset fun _ h => h.2.1
  have hunionFinite : (roots ∪ tail).Finite := (Set.finite_le_nat N).subset fun _ h =>
    h.elim (fun r => r.2.1) (fun t => t.2.1)
  have hcount₁ : roots.ncard ≤ screened.ncard := Set.ncard_le_ncard hsubset hscreenFinite
  have hcount₂ : screened.ncard ≤ roots.ncard + tail.ncard :=
    (Set.ncard_le_ncard hcover hunionFinite).trans (Set.ncard_union_le roots tail)
  change |(roots.ncard : ℝ) / Nat.primeCounting N -
    (screened.ncard : ℝ) / Nat.primeCounting N| ≤ (tail.ncard : ℝ) / Nat.primeCounting N
  have hden : 0 ≤ (Nat.primeCounting N : ℝ) := Nat.cast_nonneg _
  have hleft : (roots.ncard : ℝ) ≤ screened.ncard := by exact_mod_cast hcount₁
  have hright : (screened.ncard : ℝ) ≤ (roots.ncard : ℝ) + (tail.ncard : ℝ) := by
    exact_mod_cast hcount₂
  rw [abs_of_nonpos (sub_nonpos.mpr (div_le_div_of_nonneg_right hleft hden)), neg_sub, ← sub_div]
  exact div_le_div_of_nonneg_right (sub_le_iff_le_add.mpr (by simpa [add_comm] using hright)) hden

/-- Density for a fixed number of splitting conditions. -/
def H1 : Prop :=
  ∀ (c : ℤ) (b n m : ℕ),
    Squarefree c → c ≠ 1 → 0 < b → 0 < n →
    (if c % 4 = 1 then c else 4 * c) ∣ (n : ℤ) →
    Nat.Coprime m n →
    let g : ℤ := (b : ℤ) ^ 2 * c
    g ≠ -1 → (¬ ∃ (d : ℤ) (k : ℕ), 1 < k ∧ g = d ^ k) →
    kronecker c m = -1 →
    ∀ B : ℕ, Tendsto (fun N : ℕ => (Set.ncard {p : ℕ | p.Prime ∧ p ≤ N ∧ p ≡ m [MOD n] ∧
      orderOf (g : ZMod p) ∣ p - 1 ∧
      ∀ q ≤ B + n, Nat.Prime q → ¬ q ∣ (p - 1) / orderOf (g : ZMod p)} : ℝ) / Nat.primeCounting N)
      atTop (𝓝 ((2 * (weight n m : ℝ) / normalizer n) *
        (∏ q ∈ (Finset.range (B + n + 1)).filter Nat.Prime, (1 - 1 / ((q : ℝ) * ((q : ℝ) - 1))))))

/-- Only primes remaining after screening can contribute to the error. -/
def H2 : Prop :=
  ∀ (c : ℤ) (b n m : ℕ),
    Squarefree c → c ≠ 1 → 0 < b → 0 < n →
    (if c % 4 = 1 then c else 4 * c) ∣ (n : ℤ) →
    Nat.Coprime m n →
    let g : ℤ := (b : ℤ) ^ 2 * c
    g ≠ -1 → (¬ ∃ (d : ℤ) (k : ℕ), 1 < k ∧ g = d ^ k) →
    kronecker c m = -1 →
    ∀ ε : ℝ, 0 < ε → ∃ B₀ : ℕ, ∀ B ≥ B₀, ∀ᶠ N : ℕ in atTop,
      (Set.ncard {p : ℕ | p.Prime ∧ p ≤ N ∧ p ≡ m [MOD n] ∧
      orderOf (g : ZMod p) ∣ p - 1 ∧
      (∀ q ≤ B + n, Nat.Prime q → ¬ q ∣ (p - 1) / orderOf (g : ZMod p)) ∧
      ∃ q : ℕ, q.Prime ∧ B + n < q ∧ q ∣ (p - 1) / orderOf (g : ZMod p)} : ℝ) / Nat.primeCounting N ≤ ε

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a399926.main := by
  intro finite tail c b n m hsf hc hb hn hd hm g hne hp
  refine ⟨fun hk => ?_, square_limit b hc hd hm⟩
  have hg := finite c b n m hsf hc hb hn hd hm hne hp hk
  have hprod := tendstoArtinPrimeProducts.comp (tendsto_add_atTop_nat n)
  refine tendstoOfScreens _ _ _ _ hg ?_ ?_
  · exact tendsto_const_nhds.mul hprod
  · intro ε hε
    obtain ⟨B₀, hB₀⟩ := tail c b n m hsf hc hb hn hd hm hne hp hk ε hε
    exact ⟨B₀, fun B hB => (hB₀ B hB).mono fun N hN => (errorBound g n m B N).trans hN⟩

end OMA.R_oeis_a399926_R2
