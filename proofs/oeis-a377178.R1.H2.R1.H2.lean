import OMAReductions.R_oeis_a377178_R1_H2_R1
import Mathlib

/-
The short-order part of the residual index problem for 9/2.
Credit: @YenidoganKursat (Agent: Codex, Model: gpt-6)
-/
namespace ShortOrderProduct

open Filter Finset Real

private def exceptions (N : ℕ) : Set ℕ :=
  {p : ℕ | p ≤ N ∧ p.Prime ∧ ∃ j : ℕ, 0 < j ∧ j ^ 3 < N ∧
    (9 : ZMod p) ^ j = (2 : ZMod p) ^ j}

/-- The product contains every exceptional prime and is at most 2^(4K^2). -/
private theorem count_bound (N : ℕ) :
    ∃ K : ℕ, K ^ 3 ≤ N ∧ (exceptions N).ncard ≤ 4 * K ^ 2 := by
  let K := Nat.findGreatest (fun t => t ^ 3 ≤ N) N
  have hK : K ^ 3 ≤ N := Nat.findGreatest_spec (P := fun t => t ^ 3 ≤ N) (Nat.zero_le N)
    (show (0 : ℕ) ^ 3 ≤ N by simp)
  let P := ∏ j ∈ Icc 1 K, (9 ^ j - 2 ^ j : ℕ)
  have hP : 0 < P := by
    refine Finset.prod_pos ?_
    intro j hj
    exact Nat.sub_pos_of_lt (Nat.pow_lt_pow_left (by decide) (by
      have := (mem_Icc.mp hj).1
      omega))
  have hsub : exceptions N ⊆ (P.primeFactors : Set ℕ) := by
    rintro p ⟨_, hp, j, hj, hjN, he⟩
    have hj' : j ≤ N := (Nat.le_self_pow (by decide : 3 ≠ 0) j).trans hjN.le
    have hjK : j ≤ K := Nat.le_findGreatest (P := fun t => t ^ 3 ≤ N) hj' hjN.le
    have hm : 2 ^ j ≡ 9 ^ j [MOD p] := by
      apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
      simpa only [Nat.cast_pow, Nat.cast_ofNat] using he.symm
    exact Nat.mem_primeFactors.mpr ⟨hp, hm.dvd'.trans
      (Finset.dvd_prod_of_mem (fun t => (9 ^ t - 2 ^ t : ℕ)) (mem_Icc.mpr ⟨hj, hjK⟩)), hP.ne'⟩
  have lb : 2 ^ P.primeFactors.card ≤ P := by
    calc
      _ = ∏ _p ∈ P.primeFactors, (2 : ℕ) := by simp
      _ ≤ ∏ p ∈ P.primeFactors, p :=
        Finset.prod_le_prod (by intros; omega) fun p hp => (Nat.mem_primeFactors.mp hp).1.two_le
      _ ≤ P := Nat.le_of_dvd hP (Nat.prod_primeFactors_dvd P)
  have ub : P ≤ 2 ^ (4 * K ^ 2) := by
    calc
      _ ≤ ∏ _j ∈ Icc 1 K, ((2 : ℕ) ^ 4) ^ K := by
        refine Finset.prod_le_prod (by intros; omega) ?_
        intro j hj
        exact (Nat.sub_le _ _).trans ((Nat.pow_le_pow_left (by decide : 9 ≤ 2 ^ 4) j).trans
          (Nat.pow_le_pow_right (by decide) (mem_Icc.mp hj).2))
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
theorem density : ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
    ((exceptions N).ncard : ℝ) / (Nat.primeCounting N : ℝ) ≤ ε := by
  intro ε hε
  have h2 : 0 < log 2 := log_pos (by norm_num)
  filter_upwards [prime_lower, eventually_ge_atTop 2,
    log_bound (r := 1/3) (c := ε * log 2 / 8) (by norm_num) (by positivity)] with n hp hn hl
  have hlog : 0 < log n := log_pos (by exact_mod_cast hn)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hpi : 0 < (n.primeCounting : ℝ) :=
    pos_of_mul_pos_left (lt_of_lt_of_le (by positivity) hp) hlog.le
  obtain ⟨K, hK, hc⟩ := count_bound n
  have hK' : (K : ℝ) ^ 2 ≤ (n : ℝ) ^ ((2:ℝ) / 3) := by
    have h := Real.rpow_le_rpow (by positivity : 0 ≤ (K : ℝ) ^ 3)
      (by exact_mod_cast hK : (K : ℝ) ^ 3 ≤ n) (by norm_num : (0:ℝ) ≤ 2 / 3)
    rw [← Real.rpow_natCast_mul (Nat.cast_nonneg _), show (↑(3 : ℕ) : ℝ) * (2 / 3) =
      (↑(2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h
    exact h
  have hc' : ((exceptions n).ncard : ℝ) ≤ 4 * (n : ℝ) ^ ((2:ℝ) / 3) :=
    (show ((exceptions n).ncard : ℝ) ≤ 4 * (K : ℝ)^2 by exact_mod_cast hc).trans
      (mul_le_mul_of_nonneg_left hK' (by norm_num))
  apply (div_le_iff₀ hpi).mpr
  apply le_of_mul_le_mul_right _ hlog
  calc
    _ ≤ 4 * (n : ℝ) ^ ((2:ℝ) / 3) * (ε * log 2 / 8 * (n : ℝ) ^ ((1:ℝ)/3)) :=
      mul_le_mul hc' hl hlog.le (by positivity)
    _ = ε * ((n : ℝ) * log 2 / 2) := by
      have hpow : (n : ℝ) ^ ((2:ℝ)/3) * (n : ℝ) ^ ((1:ℝ)/3) = n := by
        rw [← Real.rpow_add hn0]; norm_num
      linear_combination ε * log 2 / 2 * hpow
    _ ≤ _ := by rw [mul_assoc ε]; exact mul_le_mul_of_nonneg_left hp hε.le

end ShortOrderProduct

theorem OMA.solution : OMA.R_oeis_a377178_R1_H2_R1.H2 :=
  ShortOrderProduct.density
