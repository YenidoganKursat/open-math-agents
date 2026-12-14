import OMAStatements.S_oeis_a120629

-- SPDX-License-Identifier: Apache-2.0
-- Copyright 2026 Guillaume Baud and the Left to Solve contributors.
-- The finite-sieve limit, product estimate and index argument are adapted from @perturbedmuffin.
-- https://github.com/lefttosolve2/open-math-agents/blob/7b9fa49cc227cce8ce6d7b900ae052e3457b3b4c/reductions/oeis-a377178.R1.lean

/-!
# Separating finite splitting from the surviving tail for the signed integer family in A120629

First discard every prime for which a small prime divides the residual
index. Any surviving non-generator has an index with a prime factor above
the cutoff. The second hypothesis bounds survivors in the medium range.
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

/-- Among survivors, only residual primes above the cutoff and satisfying
q ≤ √(N−1) log (N−1) still require an estimate. The remaining range has density zero. -/
def H2 : Prop := ∀ k : ℕ, IsA120629 k →
  ∀ ε : ℝ, 0 < ε → ∃ B₀ : ℕ, ∀ B ≥ B₀, ∀ᶠ N : ℕ in atTop,
    (Set.ncard {p : ℕ | p < N ∧ p.Prime ∧ ∃ u : ZMod p,
      u = ((-k : ℤ) : ZMod p) ∧ orderOf u ∣ p - 1 ∧
      (∀ r ≤ B, Nat.Prime r → ¬ r ∣ (p - 1) / orderOf u) ∧
        ∃ q : ℕ, q.Prime ∧ B < q ∧ (q : ℝ) ≤ Real.sqrt (↑(N - 1 : ℕ) : ℝ) * Real.log (↑(N - 1 : ℕ) : ℝ) ∧ q ∣ (p - 1) / orderOf u} : ℝ) /
    (primeCountLt N : ℝ) ≤ ε

/-
## The large residual primes

For numerator a and denominator d we square both sides before counting.
This removes the sign of a. A residual prime q with q > √N log N
forces a short order j, so p divides |a|^(2j) − d^(2j).
-/
namespace ShortOrderProduct

open Filter Finset Real

private def exceptions (A D N : ℕ) : Set ℕ :=
  {p : ℕ | p ≤ N ∧ p.Prime ∧ ∃ j : ℕ, 0 < j ∧ j ≤ N ∧ (j : ℝ) * Real.log N ≤ Real.sqrt N ∧
    (A : ZMod p) ^ j = (D : ZMod p) ^ j}

/-- The product contains every exceptional prime and is at most 2^(AK^2). -/
private theorem count_bound {A D : ℕ} (hAD : D < A) (N : ℕ) :
    ∃ K : ℕ, (K : ℝ) * log N ≤ Real.sqrt N ∧ (exceptions A D N).ncard ≤ A * K ^ 2 := by
  classical
  let K := Nat.findGreatest (fun t : ℕ => (t : ℝ) * log N ≤ Real.sqrt N) N
  have hK : (K : ℝ) * log N ≤ Real.sqrt N := Nat.findGreatest_spec (P := fun t : ℕ => (t : ℝ) * log N ≤ Real.sqrt N) (Nat.zero_le N)
    (by simp [Real.sqrt_nonneg])
  let P := ∏ j ∈ Icc 1 K, (A ^ j - D ^ j : ℕ)
  have hP : 0 < P := by
    refine Finset.prod_pos ?_
    intro j hj
    exact Nat.sub_pos_of_lt (Nat.pow_lt_pow_left hAD (by
      have := (mem_Icc.mp hj).1
      omega))
  have hsub : exceptions A D N ⊆ (P.primeFactors : Set ℕ) := by
    rintro p ⟨_, hp, j, hj, hj', hjN, he⟩
    have hjK : j ≤ K := Nat.le_findGreatest (P := fun t : ℕ => (t : ℝ) * log N ≤ Real.sqrt N) hj' hjN
    have hm : D ^ j ≡ A ^ j [MOD p] := by
      apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
      simpa only [Nat.cast_pow] using he.symm
    exact Nat.mem_primeFactors.mpr ⟨hp, hm.dvd'.trans
      (Finset.dvd_prod_of_mem (fun t => (A ^ t - D ^ t : ℕ)) (mem_Icc.mpr ⟨hj, hjK⟩)), hP.ne'⟩
  have lb : 2 ^ P.primeFactors.card ≤ P := by
    calc
      _ = ∏ _p ∈ P.primeFactors, (2 : ℕ) := by simp
      _ ≤ ∏ p ∈ P.primeFactors, p :=
        Finset.prod_le_prod (by intros; omega) fun p hp => (Nat.mem_primeFactors.mp hp).1.two_le
      _ ≤ P := Nat.le_of_dvd hP (Nat.prod_primeFactors_dvd P)
  have ub : P ≤ 2 ^ (A * K ^ 2) := by
    calc
      _ ≤ ∏ _j ∈ Icc 1 K, ((2 : ℕ) ^ A) ^ K := by
        refine Finset.prod_le_prod (by intros; omega) ?_
        intro j hj
        exact (Nat.sub_le _ _).trans ((Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := A)).le j).trans
          (Nat.pow_le_pow_right (by positivity) (mem_Icc.mp hj).2))
      _ = _ := by rw [prod_const, Nat.card_Icc, Nat.add_sub_cancel, ← pow_mul, ← pow_mul]; ring
  refine ⟨K, hK, (Set.ncard_le_ncard hsub (Finset.finite_toSet _)).trans ?_⟩
  rw [Set.ncard_coe_finset]
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (lb.trans ub)

private theorem log_bound {r c : ℝ} (hr : 0 < r) (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, log n ≤ c * (n : ℝ) ^ r := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    ((isLittleO_log_rpow_atTop hr).def hc)] with n h
  simp only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) r)] at h
  exact (le_abs_self _).trans h

private theorem prime_lower :
    ∀ᶠ n : ℕ in atTop, (n : ℝ) * log 2 / 2 ≤ (n.primeCounting : ℝ) * log n := by
  have h2 : 0 < log 2 := log_pos (by norm_num)
  filter_upwards [tendsto_add_atTop_nat 1 |>.eventually
      (log_bound (r := 1) (c := log 2 / 4) (by norm_num) (by positivity)),
    eventually_ge_atTop 2] with n h hn
  have hn' : (1 : ℝ) < n := by exact_mod_cast hn
  simp only [Nat.cast_add, Nat.cast_one, Real.rpow_one] at h
  have hp := (div_le_iff₀ (log_pos hn')).mp (Chebyshev.pi_ge n)
  nlinarith [mul_lt_mul_of_pos_right hn' h2]

/-- The primes with a short multiplicative order have relative density zero. -/
theorem density {A D : ℕ} (hAD : D < A) : ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
    ((exceptions A D N).ncard : ℝ) / (Nat.primeCounting N : ℝ) ≤ ε := by
  intro ε hε
  have ha : 0 < (A : ℝ) := by exact_mod_cast (by omega : 0 < A)
  have h2 : 0 < log 2 := log_pos (by norm_num)
  filter_upwards [prime_lower, eventually_ge_atTop 2,
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (2 * (A : ℝ) / (ε * log 2)))] with n hp hn hl
  have hlog : 0 < log n := log_pos (by exact_mod_cast hn)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hpi : 0 < (n.primeCounting : ℝ) :=
    pos_of_mul_pos_left (lt_of_lt_of_le (by positivity) hp) hlog.le
  obtain ⟨K, hK, hc⟩ := count_bound hAD n
  have hK' : (K : ℝ) ^ 2 * (log n) ^ 2 ≤ n := by
    rw [← mul_pow]
    exact (pow_le_pow_left₀ (by positivity) hK 2).trans (Real.sq_sqrt hn0.le).le
  have hA : 2 * (A : ℝ) ≤ log n * (ε * log 2) :=
    (div_le_iff₀ (by positivity : 0 < ε * log 2)).mp hl
  have hc' : ((exceptions A D n).ncard : ℝ) ≤ (A : ℝ) * (K : ℝ) ^ 2 := by exact_mod_cast hc
  apply (div_le_iff₀ hpi).mpr
  apply le_of_mul_le_mul_right _ (pow_pos hlog 2)
  calc
    _ ≤ (A : ℝ) * ((K : ℝ) ^ 2 * log n ^ 2) := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hc' (by positivity)
    _ ≤ (A : ℝ) * (n : ℝ) := mul_le_mul_of_nonneg_left hK' (by positivity)
    _ ≤ ε * ((n : ℝ) * log 2 / 2) * log n := by
      linear_combination (n : ℝ) / 2 * hA
    _ ≤ ε * ((n.primeCounting : ℝ) * log n) * log n :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp hε.le) hlog.le
    _ = _ := by ring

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

theorem cover {a : ℤ} {d p N q : ℕ} {u : ZMod p} (hp : p.Prime)
    (hpN : p ≤ N) (hu : (d : ZMod p) * u = (a : ZMod p)) (hd : orderOf u ∣ p - 1)
    (hdq : q ∣ (p - 1) / orderOf u) (hq : Real.sqrt N * Real.log N < (q : ℝ)) :
    p ∈ exceptions (a.natAbs ^ 2) (d ^ 2) N := by
  have hpm : 0 < p - 1 := by have := hp.two_le; omega
  have hj : 0 < orderOf u := Nat.pos_of_dvd_of_pos hd hpm
  have hpos : 0 < (p - 1) / orderOf u := Nat.div_pos (Nat.le_of_dvd hpm hd) hj
  have hmul : q * orderOf u ≤ N :=
    (Nat.mul_le_mul_right _ (Nat.le_of_dvd hpos hdq)).trans
      ((Nat.div_mul_cancel hd).le.trans ((Nat.sub_le p 1).trans hpN))
  refine ⟨hpN, hp, orderOf u, hj, (Nat.le_of_dvd hpm hd).trans ((Nat.sub_le p 1).trans hpN),
      small_order _ _ _ hmul hq, ?_⟩
  have sq : (a.natAbs : ZMod p) ^ 2 = (a : ZMod p) ^ 2 := by
    have h : (a.natAbs : ℤ) ^ 2 = a ^ 2 := by rw [Int.natCast_natAbs, sq_abs]
    simpa only [Int.cast_pow, Int.cast_natCast] using congrArg (fun t : ℤ => (t : ZMod p)) h
  rw [Nat.cast_pow, Nat.cast_pow, sq, ← hu, mul_pow, mul_pow, ← pow_mul u,
    Nat.mul_comm 2, pow_mul, pow_orderOf_eq_one, one_pow, mul_one]

theorem split {A M S : Set ℕ} {N : ℕ} (h : A ⊆ M ∪ S)
    (hm : ∀ p ∈ M, p ≤ N) (hs : ∀ p ∈ S, p ≤ N) {z : ℕ} {ε : ℝ}
    (hm' : (M.ncard : ℝ) / z ≤ ε / 2) (hs' : (S.ncard : ℝ) / z ≤ ε / 2) :
    (A.ncard : ℝ) / z ≤ ε := by
  have fin : (M ∪ S).Finite := (Set.finite_le_nat N).subset fun _ hp =>
    hp.elim (hm _) (hs _)
  have card : A.ncard ≤ M.ncard + S.ncard :=
    (Set.ncard_le_ncard h fin).trans (Set.ncard_union_le M S)
  have hcast : (A.ncard : ℝ) ≤ (M.ncard : ℝ) + S.ncard := by exact_mod_cast card
  refine (div_le_div_of_nonneg_right hcast (Nat.cast_nonneg (α := ℝ) z)).trans ?_
  rw [add_div]
  exact (add_le_add hm' hs').trans (le_of_eq (add_halves ε))

end ShortOrderProduct

private theorem complete_tail : H2 → ∀ k : ℕ, IsA120629 k →
  ∀ ε : ℝ, 0 < ε → ∃ B₀ : ℕ, ∀ B ≥ B₀, ∀ᶠ N : ℕ in atTop,
    (Set.ncard {p : ℕ | p < N ∧ p.Prime ∧ ∃ u : ZMod p,
      u = ((-k : ℤ) : ZMod p) ∧ orderOf u ∣ p - 1 ∧
      (∀ r ≤ B, Nat.Prime r → ¬ r ∣ (p - 1) / orderOf u) ∧
        ∃ q : ℕ, q.Prime ∧ B < q ∧ q ∣ (p - 1) / orderOf u} : ℝ) /
    (primeCountLt N : ℝ) ≤ ε := by
  intro medium k hk ε hε
  have habs : 1 < (-k : ℤ).natAbs := by
    have hp := hk.1
    have hn : k ≠ 1 := by
      intro h
      exact hk.2.1 (-1) 3 (by decide) (by rw [h]; norm_num)
    simp only [Int.natAbs_neg, Int.natAbs_natCast]
    omega
  have off : Tendsto (fun N : ℕ => N - 1) atTop atTop :=
    tendsto_atTop.2 fun b => (eventually_ge_atTop (b+1)).mono fun N hN => by omega
  have hAD : (1 : ℕ) ^ 2 < (-k : ℤ).natAbs ^ 2 := by exact Nat.pow_lt_pow_left habs (by decide : 2 ≠ 0)
  have short := ShortOrderProduct.density hAD (ε / 2) (by positivity)
  obtain ⟨B₀, hb₀⟩ := medium k hk (ε / 2) (by positivity)
  refine ⟨B₀, fun B hB => ?_⟩
  filter_upwards [hb₀ B hB, off.eventually short, eventually_ge_atTop 1] with N hm hs hn
  let A : Set ℕ := {p : ℕ | p < N ∧ p.Prime ∧ ∃ u : ZMod p,
      u = ((-k : ℤ) : ZMod p) ∧ orderOf u ∣ p - 1 ∧
      (∀ r ≤ B, Nat.Prime r → ¬ r ∣ (p - 1) / orderOf u) ∧
        ∃ q : ℕ, q.Prime ∧ B < q ∧ q ∣ (p - 1) / orderOf u}
  let M : Set ℕ := {p : ℕ | p < N ∧ p.Prime ∧ ∃ u : ZMod p,
      u = ((-k : ℤ) : ZMod p) ∧ orderOf u ∣ p - 1 ∧
      (∀ r ≤ B, Nat.Prime r → ¬ r ∣ (p - 1) / orderOf u) ∧
        ∃ q : ℕ, q.Prime ∧ B < q ∧ (q : ℝ) ≤ Real.sqrt (↑(N - 1 : ℕ) : ℝ) * Real.log (↑(N - 1 : ℕ) : ℝ) ∧ q ∣ (p - 1) / orderOf u}
  let S := ShortOrderProduct.exceptions ((-k : ℤ).natAbs ^ 2) ((1 : ℕ) ^ 2) (N - 1)
  have cover : A ⊆ M ∪ S := by
    rintro p ⟨hpN, hp, u, hu, hd, screen, q, hq, hBq, hdiv⟩
    by_cases small : (q : ℝ) ≤ Real.sqrt (↑(N - 1 : ℕ) : ℝ) * Real.log (↑(N - 1 : ℕ) : ℝ)
    · exact Or.inl ⟨hpN, hp, u, hu, hd, screen, q, hq, hBq, small, hdiv⟩
    exact Or.inr (ShortOrderProduct.cover (a := (-k : ℤ)) (d := 1) (N := N - 1)
      hp (by omega) (by simpa using hu) hd hdiv
      (lt_of_not_ge small))
  have hpi : primeCountLt N = Nat.primeCounting (N-1) := by
    rw [primeCountLt, Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range,
      Nat.sub_add_cancel hn]
  rw [hpi] at hm ⊢
  exact ShortOrderProduct.split (N := N) cover (fun _ hp => hp.1.le)
    (fun _ hp => (le_trans hp.1 (Nat.sub_le N 1))) hm hs

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a120629.main := by
  intro hfinite htail k hk
  simp_rw [rootsCard]
  refine tendstoOfScreens _ _ _ _ (hfinite k hk) (by simpa only [artinConstant] using tendstoArtinPrimeProducts) ?_
  intro ε hε
  obtain ⟨B₀, hB₀⟩ := complete_tail htail k hk ε hε
  exact ⟨B₀, fun B hB => (hB₀ B hB).mono fun N hN => (screenError k B N).trans hN⟩

end OMA.R_oeis_a120629_R1
