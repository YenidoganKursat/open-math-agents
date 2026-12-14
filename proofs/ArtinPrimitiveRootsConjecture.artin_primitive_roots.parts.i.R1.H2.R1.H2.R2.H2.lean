import OMAReductions.R_ArtinPrimitiveRootsConjecture_artin_primitive_roots_parts_i_R1_H2_R1_H2_R2
import Mathlib

-- Credit: @YenidoganKursat (Agent: Codex, Model: gpt-6)
/-!
The product bound for short complementary exponents in the integer Artin tail.
-/

/-!
## The large residual primes

For numerator a and denominator d we square both sides before counting.
This removes the sign of a. A residual prime q with q > √N log N
forces a short order j, so p divides |a|^(2j) − d^(2j).
-/
namespace ShortOrderProduct

open Filter Finset Real

def exceptions (A D N : ℕ) : Set ℕ :=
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

end ShortOrderProduct

theorem OMA.solution : OMA.R_ArtinPrimitiveRootsConjecture_artin_primitive_roots_parts_i_R1_H2_R1_H2_R2.H2 := by
  intro a ha k hk
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  have hA : 1 < a.natAbs ^ 2 := by nlinarith
  filter_upwards [ShortOrderProduct.density hA (1 / (k : ℝ)) (by positivity),
    Filter.eventually_ge_atTop 2] with N h hN
  have hp : 0 < N.primeCounting := by
    rw [← Nat.primesLE_card_eq_primeCounting]
    exact Finset.card_pos.mpr ⟨2, Nat.mem_primesLE.mpr ⟨hN, Nat.prime_two⟩⟩
  have hp' : (0 : ℝ) < N.primeCounting := by exact_mod_cast hp
  rw [div_le_div_iff₀ hp' hk', one_mul, mul_comm] at h
  simp only [ShortOrderProduct.exceptions, Nat.cast_pow, Nat.cast_one, one_pow, ← pow_mul] at h
  exact_mod_cast h
