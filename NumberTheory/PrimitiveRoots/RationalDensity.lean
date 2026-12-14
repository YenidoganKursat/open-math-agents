/-
Copyright 2026 Skyler Niedzielski.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

-- Adapted from @markprizmic1-source/artin-lean at
-- 2d3fe54851211576235cba6c82e85b45a2ba8dda.
-- The estimates in LargePrimeRange.lean and ERHReduction.lean are
-- specialized to a quotient by two. The main term has exactly the
-- degrees for two. The excluded prime set is independent of the level.
module

public import Mathlib
public import NumberTheory.PrimitiveRoots.RationalSplitting
import all FormalConjecturesProofs.Artin.ERHReduction

/-! # The four ranges of the sieve for rational primitive roots -/

@[expose] public section
open ArtinLayerA ArtinLayerB Complex Filter NumberField Topology
open scoped BigOperators Classical
namespace NumberTheory.PrimitiveRoots.Radicals
noncomputable section

/-- Primes `p < x` satisfying `splits a q p` for some prime `q > ξ`. -/
noncomputable def largePrimes (a : ℤ) (x : ℕ) (ξ : ℝ) : Finset ℕ :=
  open scoped Classical in
  (Finset.range x).filter fun p => ∃ q : ℕ, q.Prime ∧ ξ < (q : ℝ) ∧ splits a q p

private lemma card_primeFactors_le_log2 {N : ℕ} (hN : 0 < N) :
    N.primeFactors.card ≤ Nat.log 2 N := by
  have h1 : 2 ^ N.primeFactors.card ≤ N := by
    calc 2 ^ N.primeFactors.card
        = ∏ _p ∈ N.primeFactors, 2 := by simp
      _ ≤ ∏ p ∈ N.primeFactors, p :=
          Finset.prod_le_prod fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
      _ ≤ N := Nat.le_of_dvd hN (Nat.prod_primeFactors_dvd N)
  exact Nat.le_log_of_pow_le (by norm_num) h1

private lemma log2_pow_le (b e : ℕ) :
    Nat.log 2 (b ^ e) ≤ e * (Nat.log 2 b + 1) := by
  have hlt : b < 2 ^ (Nat.log 2 b + 1) := Nat.lt_pow_succ_log_self (by norm_num) b
  have hpow : b ^ e ≤ 2 ^ (e * (Nat.log 2 b + 1)) := by
    rw [mul_comm, pow_mul]
    exact Nat.pow_le_pow_left hlt.le e
  calc Nat.log 2 (b ^ e)
      ≤ Nat.log 2 (2 ^ (e * (Nat.log 2 b + 1))) := Nat.log_mono_right hpow
    _ = e * (Nat.log 2 b + 1) := Nat.log_pow (by norm_num) _

/-- A large index yields a prime divisor of a difference of powers. For `|a| > 2`, `ξ > 0`, and `M = ⌊x / ξ⌋₊`,
the number of primes `p < x` splitting in `K_q` for some prime `q > ξ` is at most
`M * (M + 1) * (Nat.log 2 (2*a).natAbs + 1)`. -/
theorem card_largePrimes_le {a : ℤ} (ha : 2 < a.natAbs) (x : ℕ) {ξ : ℝ} (hξ : 0 < ξ) :
    (largePrimes a x ξ).card ≤
      ⌊(x : ℝ) / ξ⌋₊ * (⌊(x : ℝ) / ξ⌋₊ + 1) * (Nat.log 2 (2*a).natAbs + 1) := by
  classical
  set M : ℕ := ⌊(x : ℝ) / ξ⌋₊
  have hsub : largePrimes a x ξ ⊆
      (Finset.Icc 1 M).biUnion (fun m => (a.natAbs ^ (2 * m) - 2 ^ (2 * m)).primeFactors) := by
    intro p hp
    rw [largePrimes, Finset.mem_filter, Finset.mem_range] at hp
    rcases hp with ⟨hpx, q, hq, hξq, hpp, _, hqd, hqpow⟩
    set m : ℕ := (p - 1) / q
    have hp1 : 0 < p - 1 := Nat.sub_pos_of_lt hpp.one_lt
    have hm1 : 1 ≤ m := Nat.div_pos (Nat.le_of_dvd hp1 hqd) hq.pos
    have hm_mul : m * q = p - 1 := Nat.div_mul_cancel hqd
    have hm_le : m ≤ M := by
      apply Nat.le_floor
      rw [le_div_iff₀ hξ]
      have h1 : (m : ℝ) * ξ ≤ (m : ℝ) * (q : ℝ) := by gcongr
      have h2 : (m : ℝ) * (q : ℝ) = ((p - 1 : ℕ) : ℝ) := by exact_mod_cast hm_mul
      have h3 : ((p - 1 : ℕ) : ℝ) ≤ (x : ℝ) := by exact_mod_cast (show p - 1 ≤ x by omega)
      linarith
    rw [Finset.mem_biUnion]
    refine ⟨m, Finset.mem_Icc.mpr ⟨hm1, hm_le⟩, ?_⟩
    have hpow2 : (a : ZMod p) ^ (2 * m) = 2 ^ (2*m) := by
      rw [mul_comm 2, pow_mul, hqpow, pow_mul]
    have hpow_abs : ((a.natAbs ^ (2 * m) : ℕ) : ℤ) = a ^ (2 * m) := by
      push_cast
      rw [pow_mul, pow_mul, sq_abs]
    have hgt1 : 2 ^ (2*m) < a.natAbs ^ (2*m) :=
      Nat.pow_lt_pow_left ha (by omega)
    have hdvdZ : (p : ℤ) ∣ ((a.natAbs ^ (2 * m) - 2 ^ (2 * m) : ℕ) : ℤ) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_sub hgt1.le, hpow_abs]
      push_cast
      rw [hpow2, sub_self]
    have hdvdN : p ∣ a.natAbs ^ (2 * m) - 2 ^ (2 * m) := Int.ofNat_dvd.mp hdvdZ
    exact Nat.mem_primeFactors.mpr ⟨hpp, hdvdN, by omega⟩
  calc (largePrimes a x ξ).card
      ≤ ((Finset.Icc 1 M).biUnion (fun m => (a.natAbs ^ (2 * m) - 2 ^ (2 * m)).primeFactors)).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ m ∈ Finset.Icc 1 M, (a.natAbs ^ (2 * m) - 2 ^ (2 * m)).primeFactors.card :=
        Finset.card_biUnion_le
    _ ≤ ∑ m ∈ Finset.Icc 1 M, 2 * m * (Nat.log 2 (2*a).natAbs + 1) := by
        refine Finset.sum_le_sum fun m hm => ?_
        have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
        have hgt1 : 2 ^ (2*m) < a.natAbs ^ (2*m) :=
          Nat.pow_lt_pow_left ha (by omega)
        calc (a.natAbs ^ (2 * m) - 2 ^ (2 * m)).primeFactors.card
            ≤ Nat.log 2 (a.natAbs ^ (2 * m) - 2 ^ (2 * m)) := card_primeFactors_le_log2 (by omega)
          _ ≤ Nat.log 2 (a.natAbs ^ (2 * m)) := Nat.log_mono_right (Nat.sub_le _ _)
          _ ≤ 2 * m * (Nat.log 2 (2*a).natAbs + 1) := by
            apply (log2_pow_le a.natAbs (2*m)).trans
            apply Nat.mul_le_mul_left
            exact Nat.add_le_add_right (Nat.log_mono_right (by
              rw [Int.natAbs_mul, show (2 : ℤ).natAbs = 2 by decide]; omega)) _
    _ = (∑ m ∈ Finset.Icc 1 M, 2 * m) * (Nat.log 2 (2*a).natAbs + 1) := by
        rw [Finset.sum_mul]
    _ = M * (M + 1) * (Nat.log 2 (2*a).natAbs + 1) := by
        congr 1
        induction M with
        | zero => simp
        | succ k ih =>
          rw [Finset.sum_Icc_succ_top (by omega), ih]
          ring


theorem middle_tail (a : ℤ) :
    Tendsto (fun x : ℕ =>
      (∑ q ∈ (Finset.Ioc ⌊Real.sqrt (x : ℝ) / (Real.log (x : ℝ)) ^ 6⌋₊
        ⌊Real.sqrt (x : ℝ) * Real.log (x : ℝ)⌋₊).filter Nat.Prime,
        (splitPrimes a q x : ℝ)) / (primeCountLt x : ℝ))
      atTop (𝓝 0) := by
  obtain ⟨C, hC, hBT⟩ := brun_titchmarsh_prime_mod_one
  have hlog_inf : Tendsto (fun x : ℕ => Real.log (x : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hinv_log : Tendsto (fun x : ℕ => (1 : ℝ) / Real.log (x : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hlog_inf
  have hloglog :
      Tendsto (fun x : ℕ => Real.log (Real.log (x : ℝ)) / Real.log (x : ℝ)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun y : ℝ => Real.log y / y) atTop (𝓝 0) := by
      simpa [Real.rpow_one] using
        (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1)).tendsto_div_nhds_zero
    exact h1.comp hlog_inf
  have hlog_over_x14 := tendsto_log_pow_div_rpow_erh 1 (by norm_num : (0 : ℝ) < 1 / 4)
  have hlog6_over_x14 := tendsto_log_pow_div_rpow_erh 6 (by norm_num : (0 : ℝ) < 1 / 4)
  have hdom : Tendsto (fun x : ℕ =>
      (1280 * C) * (14 * (Real.log (Real.log (x : ℝ)) / Real.log (x : ℝ)) +
        5 * (1 / Real.log (x : ℝ)))) atTop (𝓝 0) := by
    simpa using ((hloglog.const_mul 14).add (hinv_log.const_mul 5)).const_mul (1280 * C)
  refine squeeze_zero' ?_ ?_ hdom
  · filter_upwards [eventually_ge_atTop 2] with x _
    exact div_nonneg (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) (Nat.cast_nonneg _)
  · filter_upwards [eventually_ge_atTop 1000, primeCountLt_ge_chebyshev_erh,
      hlog_inf.eventually_ge_atTop 8,
      hlog_over_x14.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
      hlog6_over_x14.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))]
      with x hx hpi hlog8 hrat1 hrat6
    have hxR : (1000 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
    have hxpos : (0 : ℝ) < (x : ℝ) := by linarith
    have hlog_pos : 0 < Real.log (x : ℝ) := by linarith
    set ξ₂ := Real.sqrt (x : ℝ) / (Real.log (x : ℝ)) ^ 6
    set ξ₃ := Real.sqrt (x : ℝ) * Real.log (x : ℝ)
    set m₂ := ⌊ξ₂⌋₊
    set m₃ := ⌊ξ₃⌋₊
    have hx14_pos : 0 < (x : ℝ) ^ (1 / 4 : ℝ) := by positivity
    have hx14_sq : (x : ℝ) ^ (1 / 4 : ℝ) * (x : ℝ) ^ (1 / 4 : ℝ) = Real.sqrt (x : ℝ) := by
      rw [← Real.rpow_add hxpos, show (1 / 4 : ℝ) + 1 / 4 = 1 / 2 by norm_num, Real.sqrt_eq_rpow]
    have hx14_ge : (5 : ℝ) ≤ (x : ℝ) ^ (1 / 4 : ℝ) := by
      have h5 : (5 : ℝ) ^ (4 : ℕ) = 625 := by norm_num
      have h1 : (5 : ℝ) = (625 : ℝ) ^ (1 / 4 : ℝ) := by
        rw [← h5, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 5)]; norm_num
      rw [h1]; exact Real.rpow_le_rpow (by norm_num) (by linarith) (by norm_num)
    have hxi2_ge : 2 * (x : ℝ) ^ (1 / 4 : ℝ) ≤ ξ₂ := by
      have h1 : (Real.log (x : ℝ)) ^ 6 < (1 / 2 : ℝ) * (x : ℝ) ^ (1 / 4 : ℝ) :=
        (div_lt_iff₀ hx14_pos).mp hrat6
      rw [show ξ₂ = Real.sqrt (x : ℝ) / (Real.log (x : ℝ)) ^ 6 from rfl,
        le_div_iff₀ (by positivity)]
      nlinarith [hx14_sq]
    have hm₂_ge_rpow : (x : ℝ) ^ (1 / 4 : ℝ) ≤ (m₂ : ℝ) := by
      have := Nat.sub_one_lt_floor ξ₂; linarith
    have hm₂_ge4 : 4 ≤ m₂ := Nat.le_floor (by norm_num; linarith)
    have hxi3_le : ξ₃ ≤ (1 / 2 : ℝ) * ((x : ℝ) ^ (3 / 4 : ℝ)) := by
      have h1 : Real.log (x : ℝ) < (1 / 2 : ℝ) * (x : ℝ) ^ (1 / 4 : ℝ) := by
        simpa [pow_one] using (div_lt_iff₀ hx14_pos).mp hrat1
      have h34 : Real.sqrt (x : ℝ) * (x : ℝ) ^ (1 / 4 : ℝ) = (x : ℝ) ^ (3 / 4 : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add hxpos]; norm_num
      have : ξ₃ = Real.sqrt (x : ℝ) * Real.log (x : ℝ) := rfl
      nlinarith [Real.sqrt_nonneg (x : ℝ)]
    have hm₂_le_m₃ : m₂ ≤ m₃ := by
      refine Nat.floor_mono ?_
      have h1 : (1 : ℝ) ≤ (Real.log (x : ℝ)) ^ 6 := one_le_pow₀ (by linarith)
      have h2 : ξ₂ ≤ Real.sqrt (x : ℝ) := div_le_self (Real.sqrt_nonneg _) h1
      have h3 : Real.sqrt (x : ℝ) ≤ ξ₃ := by
        have : ξ₃ = Real.sqrt (x : ℝ) * Real.log (x : ℝ) := rfl
        nlinarith [Real.sqrt_nonneg (x : ℝ)]
      linarith
    have hlog_m₂ : (1 / 4 : ℝ) * Real.log (x : ℝ) ≤ Real.log (m₂ : ℝ) := by
      have h1 := Real.log_le_log hx14_pos hm₂_ge_rpow
      rwa [Real.log_rpow hxpos] at h1
    have hsplit_le : ∀ q ∈ (Finset.Ioc m₂ m₃).filter Nat.Prime,
        (splitPrimes a q x : ℝ) ≤ (8 * C * (x : ℝ) / Real.log (x : ℝ)) * (1 / (q : ℝ)) := by
      intro q hq
      rcases Finset.mem_filter.mp hq with ⟨hqI, hqp⟩
      rcases Finset.mem_Ioc.mp hqI with ⟨_, hqm₃⟩
      have hqR_le : (q : ℝ) ≤ (1 / 2 : ℝ) * (x : ℝ) ^ (3 / 4 : ℝ) :=
        (show (q : ℝ) ≤ (m₃ : ℝ) by exact_mod_cast hqm₃).trans
          ((Nat.floor_le (by positivity)).trans hxi3_le)
      have hx34_le_x : (x : ℝ) ^ (3 / 4 : ℝ) ≤ (x : ℝ) := by
        calc (x : ℝ) ^ (3 / 4 : ℝ) ≤ (x : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
          _ = (x : ℝ) := Real.rpow_one _
      have h2qx : 2 * q ≤ x := by
        have : (2 * q : ℝ) ≤ (x : ℝ) := by linarith
        exact_mod_cast this
      have hcard_le : (splitPrimes a q x : ℝ) ≤
          (((Finset.range x).filter fun p : ℕ => p.Prime ∧ q ∣ (p - 1)).card : ℝ) := by
        classical
        unfold splitPrimes
        refine Nat.cast_le.mpr (Finset.card_le_card fun p hp => ?_)
        rcases Finset.mem_filter.mp hp with ⟨hpx, hpp, _, hqd, _⟩
        exact Finset.mem_filter.mpr ⟨hpx, hpp, hqd⟩
      have hbt := hBT q x hqp h2qx
      have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hqp.two_le
      have hq1_ge : (q : ℝ) / 2 ≤ (q : ℝ) - 1 := by linarith
      have hxq_ge : (x : ℝ) ^ (1 / 4 : ℝ) ≤ (x : ℝ) / (q : ℝ) := by
        rw [le_div_iff₀ (by linarith : (0 : ℝ) < (q : ℝ))]
        have hmul : (x : ℝ) ^ (1 / 4 : ℝ) * (x : ℝ) ^ (3 / 4 : ℝ) = (x : ℝ) := by
          rw [← Real.rpow_add hxpos]; norm_num
        nlinarith [hx14_pos]
      have hlog_xq : (1 / 4 : ℝ) * Real.log (x : ℝ) ≤ Real.log ((x : ℝ) / (q : ℝ)) := by
        have h1 := Real.log_le_log hx14_pos hxq_ge
        rwa [Real.log_rpow hxpos] at h1
      have hden_le : (q : ℝ) / 2 * ((1 / 4 : ℝ) * Real.log (x : ℝ)) ≤
          ((q : ℝ) - 1) * Real.log ((x : ℝ) / (q : ℝ)) :=
        mul_le_mul hq1_ge hlog_xq (by positivity) (by linarith)
      calc (splitPrimes a q x : ℝ)
          ≤ C * (x : ℝ) / (((q : ℝ) - 1) * Real.log ((x : ℝ) / (q : ℝ))) := hcard_le.trans hbt
        _ ≤ C * (x : ℝ) / ((q : ℝ) / 2 * ((1 / 4 : ℝ) * Real.log (x : ℝ))) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hden_le
        _ = (8 * C * (x : ℝ) / Real.log (x : ℝ)) * (1 / (q : ℝ)) := by field_simp; ring
    have hsum_le :
        (∑ q ∈ (Finset.Ioc m₂ m₃).filter Nat.Prime, (splitPrimes a q x : ℝ)) ≤
          (8 * C * (x : ℝ) / Real.log (x : ℝ)) *
            (10 * ((Nat.log 2 (m₃ / m₂) : ℝ) + 1) / Real.log (m₂ : ℝ)) := by
      calc (∑ q ∈ (Finset.Ioc m₂ m₃).filter Nat.Prime, (splitPrimes a q x : ℝ))
          ≤ ∑ q ∈ (Finset.Ioc m₂ m₃).filter Nat.Prime,
              (8 * C * (x : ℝ) / Real.log (x : ℝ)) * (1 / (q : ℝ)) := Finset.sum_le_sum hsplit_le
        _ = (8 * C * (x : ℝ) / Real.log (x : ℝ)) *
              ∑ q ∈ (Finset.Ioc m₂ m₃).filter Nat.Prime, (1 / (q : ℝ)) :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ (8 * C * (x : ℝ) / Real.log (x : ℝ)) *
              (10 * ((Nat.log 2 (m₃ / m₂) : ℝ) + 1) / Real.log (m₂ : ℝ)) :=
            mul_le_mul_of_nonneg_left (sum_inv_primes_Ioc_le_erh hm₂_ge4 hm₂_le_m₃) (by positivity)
    have hnatlog_le : (Nat.log 2 (m₃ / m₂) : ℝ) + 1 ≤
        14 * Real.log (Real.log (x : ℝ)) + 5 := by
      have hratio_le : ((m₃ / m₂ : ℕ) : ℝ) ≤ 2 * (Real.log (x : ℝ)) ^ 7 := by
        have hm₂_ge_half : ξ₂ / 2 ≤ (m₂ : ℝ) := by have := Nat.sub_one_lt_floor ξ₂; linarith
        have hm₃_le : (m₃ : ℝ) ≤ ξ₃ := Nat.floor_le (by positivity)
        have hdiv : ((m₃ / m₂ : ℕ) : ℝ) ≤ (m₃ : ℝ) / (m₂ : ℝ) := by
          rw [le_div_iff₀ (by positivity)]
          exact_mod_cast Nat.div_mul_le_self m₃ m₂
        calc ((m₃ / m₂ : ℕ) : ℝ) ≤ (m₃ : ℝ) / (m₂ : ℝ) := hdiv
          _ ≤ ξ₃ / (ξ₂ / 2) := div_le_div₀ (by positivity) hm₃_le (by positivity) hm₂_ge_half
          _ = 2 * (Real.log (x : ℝ)) ^ 7 := by
              simp only [ξ₂, ξ₃]
              have hsq : Real.sqrt (x : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hxpos).ne'
              field_simp
      have h1 : (Nat.log 2 (m₃ / m₂) : ℝ) ≤ 2 * Real.log (2 * (Real.log (x : ℝ)) ^ 7) := by
        by_cases h0 : m₃ / m₂ = 0
        · rw [h0, Nat.log_zero_right, Nat.cast_zero]
          have : (1 : ℝ) ≤ (Real.log (x : ℝ)) ^ 7 := one_le_pow₀ (by linarith)
          have := Real.log_nonneg (show (1 : ℝ) ≤ 2 * (Real.log (x : ℝ)) ^ 7 by linarith)
          linarith
        · have hpow : (2 : ℝ) ^ (Nat.log 2 (m₃ / m₂)) ≤ 2 * (Real.log (x : ℝ)) ^ 7 :=
            (show (2 : ℝ) ^ (Nat.log 2 (m₃ / m₂)) ≤ ((m₃ / m₂ : ℕ) : ℝ) by
              exact_mod_cast Nat.pow_log_le_self 2 h0).trans hratio_le
          have hlog := Real.log_le_log (by positivity) hpow
          rw [Real.log_pow] at hlog
          have hlog2 : (0.5 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
          nlinarith
      have hlog_prod : Real.log (2 * (Real.log (x : ℝ)) ^ 7) =
          Real.log 2 + 7 * Real.log (Real.log (x : ℝ)) := by
        rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
        push_cast; ring
      have hlog2_lt : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
      linarith
    have hdiv_step :
        (∑ q ∈ (Finset.Ioc m₂ m₃).filter Nat.Prime, (splitPrimes a q x : ℝ)) /
          (primeCountLt x : ℝ) ≤
        (8 * C * (x : ℝ) / Real.log (x : ℝ)) *
          (10 * ((Nat.log 2 (m₃ / m₂) : ℝ) + 1) / Real.log (m₂ : ℝ)) /
          ((1 / 4 : ℝ) * (x : ℝ) / Real.log (x : ℝ)) :=
      div_le_div₀ (by positivity) hsum_le (by positivity) hpi
    have hsimp : (8 * C * (x : ℝ) / Real.log (x : ℝ)) *
          (10 * ((Nat.log 2 (m₃ / m₂) : ℝ) + 1) / Real.log (m₂ : ℝ)) /
          ((1 / 4 : ℝ) * (x : ℝ) / Real.log (x : ℝ)) =
        320 * C * ((Nat.log 2 (m₃ / m₂) : ℝ) + 1) / Real.log (m₂ : ℝ) := by
      have hlogm₂_ne : Real.log (m₂ : ℝ) ≠ 0 := (lt_of_lt_of_le (by positivity) hlog_m₂).ne'
      field_simp; ring
    have hfinal : 320 * C * ((Nat.log 2 (m₃ / m₂) : ℝ) + 1) / Real.log (m₂ : ℝ) ≤
        1280 * C * (14 * (Real.log (Real.log (x : ℝ)) / Real.log (x : ℝ)) +
          5 * (1 / Real.log (x : ℝ))) := by
      have hll_nn : 0 ≤ Real.log (Real.log (x : ℝ)) := Real.log_nonneg (by linarith)
      calc 320 * C * ((Nat.log 2 (m₃ / m₂) : ℝ) + 1) / Real.log (m₂ : ℝ)
          ≤ 320 * C * (14 * Real.log (Real.log (x : ℝ)) + 5) / ((1 / 4 : ℝ) * Real.log (x : ℝ)) :=
            div_le_div₀ (by positivity) (by nlinarith) (by positivity) hlog_m₂
        _ = 1280 * C * (14 * (Real.log (Real.log (x : ℝ)) / Real.log (x : ℝ)) +
              5 * (1 / Real.log (x : ℝ))) := by field_simp; ring
    linarith

private lemma small_tail {a : ℤ} {c C : ℝ} (hc : 0 < c) (hC : 0 ≤ C)
    (hdeg : ∀ k : ℕ, Squarefree k → c * (k : ℝ) * (Nat.totient k : ℝ) ≤ (kummerDeg 2 k : ℝ))
    (hbound : ∀ (k : ℕ), Squarefree k → ∀ (x : ℕ), 2 ≤ x →
      |(splitPrimes a k x : ℝ) - (primeCountLt x : ℝ) / (kummerDeg 2 k : ℝ)| ≤
        C * (Real.sqrt (x : ℝ) * (Real.log (x : ℝ)) ^ 3 *
              Real.log (2 * (k : ℝ) * (((2*a).natAbs : ℝ) + 1) * (x : ℝ)) +
            Real.log (2 * (k : ℝ) * (((2*a).natAbs : ℝ) + 1)))) :
    Tendsto (fun x : ℕ =>
      (∑ q ∈ (Finset.Ioc ⌊Real.log (x : ℝ) / 6⌋₊
        ⌊Real.sqrt (x : ℝ) / (Real.log (x : ℝ)) ^ 6⌋₊).filter Nat.Prime,
        (splitPrimes a q x : ℝ)) / (primeCountLt x : ℝ))
      atTop (𝓝 0) := by
  have hlog_inf : Tendsto (fun x : ℕ => Real.log (x : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hinv_log : Tendsto (fun x : ℕ => 1 / Real.log (x : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hlog_inf
  have hxi2_inf :
      Tendsto (fun x : ℕ => Real.sqrt (x : ℝ) / (Real.log (x : ℝ)) ^ 6) atTop atTop := by
    have h1 := tendsto_log_pow_div_rpow_erh 6 (by norm_num : (0 : ℝ) < 1 / 2)
    have hpos : ∀ᶠ x : ℕ in atTop, 0 < (Real.log (x : ℝ)) ^ 6 / (x : ℝ) ^ (1 / 2 : ℝ) := by
      filter_upwards [eventually_ge_atTop 10] with x hx
      have hxR : (10 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
      have : 0 < Real.log (x : ℝ) := Real.log_pos (by linarith)
      positivity
    have hinv := Filter.Tendsto.inv_tendsto_nhdsGT_zero
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h1 hpos)
    refine hinv.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with x _
    simp only [Pi.inv_apply, inv_div, Real.sqrt_eq_rpow]
  have hxi2_ratio : Tendsto (fun x : ℕ =>
      Real.log (Real.sqrt (x : ℝ) / (Real.log (x : ℝ)) ^ 6) / Real.log (x : ℝ))
      atTop (𝓝 (1 / 2)) := by
    have hloglog :
        Tendsto (fun x : ℕ => Real.log (Real.log (x : ℝ)) / Real.log (x : ℝ)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun y : ℝ => Real.log y / y) atTop (𝓝 0) := by
        simpa [Real.rpow_one] using
          (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1)).tendsto_div_nhds_zero
      exact h1.comp hlog_inf
    have hlim : Tendsto
        (fun x : ℕ => (1 / 2 : ℝ) - 6 * (Real.log (Real.log (x : ℝ)) / Real.log (x : ℝ)))
        atTop (𝓝 (1 / 2)) := by simpa using tendsto_const_nhds.sub (hloglog.const_mul 6)
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop 10] with x hx
    have hxR : (10 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
    have hlog_pos : 0 < Real.log (x : ℝ) := Real.log_pos (by linarith)
    rw [Real.log_div (Real.sqrt_ne_zero'.mpr (by linarith)) (by positivity),
      Real.log_sqrt (by linarith), Real.log_pow]
    push_cast; field_simp
  set K₂ : ℝ := 12 / c + 300 * C * (2 + Real.log (2 * (((2*a).natAbs : ℝ) + 1)))
  refine squeeze_zero' ?_ ?_ (by simpa [div_eq_mul_inv] using hinv_log.const_mul K₂ :
      Tendsto (fun x : ℕ => K₂ / Real.log (x : ℝ)) atTop (𝓝 0))
  · filter_upwards [eventually_ge_atTop 2] with x _
    exact div_nonneg (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) (Nat.cast_nonneg _)
  · filter_upwards [eventually_ge_atTop 1000, primeCountLt_ge_chebyshev_erh,
      hlog_inf.eventually_ge_atTop 24, hxi2_inf.eventually_ge_atTop 10,
      hxi2_ratio.eventually (lt_mem_nhds (by norm_num : (1 / 4 : ℝ) < 1 / 2))]
      with x hx hpi hlog24 hxi2_10 hxi2_rat_gt
    have hxR : (1000 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
    have hxpos : (0 : ℝ) < (x : ℝ) := by linarith
    have hlog_pos : 0 < Real.log (x : ℝ) := by linarith
    have hlogA0 : 0 ≤ Real.log (2 * (((2*a).natAbs : ℝ) + 1)) :=
      Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (2*a).natAbs])
    set m₁ := ⌊Real.log (x : ℝ) / 6⌋₊
    set ξ₂ := Real.sqrt (x : ℝ) / (Real.log (x : ℝ)) ^ 6
    set m₂ := ⌊ξ₂⌋₊
    have hm₁_ge : 4 ≤ m₁ := Nat.le_floor (by norm_num; linarith)
    have hm₂_ge : 10 ≤ m₂ := Nat.le_floor (by norm_num; linarith)
    have hpi_pos : (0 : ℝ) < (primeCountLt x : ℝ) := lt_of_lt_of_le (by positivity) hpi
    have hsplit_le : ∀ q ∈ (Finset.Ioc m₁ m₂).filter Nat.Prime,
        (splitPrimes a q x : ℝ) ≤
          (primeCountLt x : ℝ) / (c * (q : ℝ) * ((q : ℝ) - 1)) +
          3 * C * (2 + Real.log (2 * (((2*a).natAbs : ℝ) + 1))) *
            (Real.sqrt (x : ℝ) * (Real.log (x : ℝ)) ^ 4) := by
      intro q hq
      have hqp : q.Prime := (Finset.mem_filter.mp hq).2
      have hqsq : Squarefree q := hqp.squarefree
      have hq_le_x : (q : ℝ) ≤ (x : ℝ) := by
        have h1 : q ≤ m₂ := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1).2
        have h2 : (m₂ : ℝ) ≤ ξ₂ := Nat.floor_le (by positivity)
        have h3 : ξ₂ ≤ Real.sqrt (x : ℝ) :=
          div_le_self (Real.sqrt_nonneg _) (one_le_pow₀ (by linarith))
        have h4 : Real.sqrt (x : ℝ) ≤ (x : ℝ) := by
          rw [Real.sqrt_le_iff]; exact ⟨hxpos.le, by nlinarith⟩
        exact (show (q : ℝ) ≤ (m₂ : ℝ) by exact_mod_cast h1).trans (h2.trans (h3.trans h4))
      have hb := (abs_sub_le_iff.mp (hbound q hqsq x (by omega))).1
      have htot : (Nat.totient q : ℝ) = (q : ℝ) - 1 := by
        rw [Nat.totient_prime hqp, Nat.cast_sub hqp.one_lt.le, Nat.cast_one]
      have hdeg_q : c * (q : ℝ) * ((q : ℝ) - 1) ≤ (kummerDeg 2 q : ℝ) := by
        rw [← htot]; exact hdeg q hqsq
      have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hqp.two_le
      have hmain_q : (primeCountLt x : ℝ) / (kummerDeg 2 q : ℝ) ≤
          (primeCountLt x : ℝ) / (c * (q : ℝ) * ((q : ℝ) - 1)) :=
        div_le_div_of_nonneg_left hpi_pos.le
          (mul_pos (mul_pos hc (by linarith only [hq2])) (by linarith only [hq2])) hdeg_q
      have hlog2qa : Real.log (2 * (q : ℝ) * (((2*a).natAbs : ℝ) + 1)) ≤
          Real.log (x : ℝ) + Real.log (2 * (((2*a).natAbs : ℝ) + 1)) := by
        rw [show 2 * (q : ℝ) * (((2*a).natAbs : ℝ) + 1) =
              (q : ℝ) * (2 * (((2*a).natAbs : ℝ) + 1)) by ring,
          Real.log_mul (by linarith) (by positivity)]
        linarith [Real.log_le_log (by linarith) hq_le_x]
      have hlog2qax : Real.log (2 * (q : ℝ) * (((2*a).natAbs : ℝ) + 1) * (x : ℝ)) ≤
          2 * Real.log (x : ℝ) + Real.log (2 * (((2*a).natAbs : ℝ) + 1)) := by
        rw [Real.log_mul (by positivity) hxpos.ne']; linarith
      have hsqrt1 : (1 : ℝ) ≤ Real.sqrt (x : ℝ) := by
        rw [Real.le_sqrt (by norm_num) hxpos.le]; linarith
      have hlog1 : (1 : ℝ) ≤ Real.log (x : ℝ) := by linarith only [hlog24]
      have hlog3_le4 : (Real.log (x : ℝ)) ^ 3 ≤ (Real.log (x : ℝ)) ^ 4 := by
        have h3 : 0 ≤ (Real.log (x : ℝ)) ^ 3 := by positivity
        nlinarith only [hlog1, h3]
      have hSL : (1 : ℝ) ≤ Real.sqrt (x : ℝ) * (Real.log (x : ℝ)) ^ 4 := by
        have h4 : (1 : ℝ) ≤ (Real.log (x : ℝ)) ^ 4 := one_le_pow₀ hlog1
        nlinarith only [hsqrt1, h4]
      have hSL_log : Real.log (x : ℝ) ≤ Real.sqrt (x : ℝ) * (Real.log (x : ℝ)) ^ 4 := by
        have h3 : (1 : ℝ) ≤ (Real.log (x : ℝ)) ^ 3 := one_le_pow₀ hlog1
        have h4 : Real.log (x : ℝ) ≤ (Real.log (x : ℝ)) ^ 4 := by nlinarith only [hlog_pos, h3]
        nlinarith only [hsqrt1, h4, hlog_pos]
      have hinner1 : Real.sqrt (x : ℝ) * (Real.log (x : ℝ)) ^ 3 *
            Real.log (2 * (q : ℝ) * (((2*a).natAbs : ℝ) + 1) * (x : ℝ)) ≤
          (2 + Real.log (2 * (((2*a).natAbs : ℝ) + 1))) *
            (Real.sqrt (x : ℝ) * (Real.log (x : ℝ)) ^ 4) := by
        have h1 := mul_le_mul_of_nonneg_left hlog2qax
          (show 0 ≤ Real.sqrt (x : ℝ) * (Real.log (x : ℝ)) ^ 3 by positivity)
        have h2 : Real.sqrt (x : ℝ) * (Real.log (x : ℝ)) ^ 3 *
              Real.log (2 * (((2*a).natAbs : ℝ) + 1)) ≤
            Real.sqrt (x : ℝ) * (Real.log (x : ℝ)) ^ 4 *
              Real.log (2 * (((2*a).natAbs : ℝ) + 1)) := by gcongr
        linarith only [h1, h2]
      have hinner2 : Real.log (2 * (q : ℝ) * (((2*a).natAbs : ℝ) + 1)) ≤
          (2 + Real.log (2 * (((2*a).natAbs : ℝ) + 1))) *
            (Real.sqrt (x : ℝ) * (Real.log (x : ℝ)) ^ 4) := by
        have hA_le := le_mul_of_one_le_right hlogA0 hSL
        linarith only [hlog2qa, hSL_log, hA_le, hSL]
      have herr : C * (Real.sqrt (x : ℝ) * (Real.log (x : ℝ)) ^ 3 *
            Real.log (2 * (q : ℝ) * (((2*a).natAbs : ℝ) + 1) * (x : ℝ)) +
          Real.log (2 * (q : ℝ) * (((2*a).natAbs : ℝ) + 1))) ≤
          3 * C * (2 + Real.log (2 * (((2*a).natAbs : ℝ) + 1))) *
            (Real.sqrt (x : ℝ) * (Real.log (x : ℝ)) ^ 4) := by
        have hnn : 0 ≤ (2 + Real.log (2 * (((2*a).natAbs : ℝ) + 1))) *
            (Real.sqrt (x : ℝ) * (Real.log (x : ℝ)) ^ 4) := by positivity
        have hsum_in : Real.sqrt (x : ℝ) * (Real.log (x : ℝ)) ^ 3 *
              Real.log (2 * (q : ℝ) * (((2*a).natAbs : ℝ) + 1) * (x : ℝ)) +
            Real.log (2 * (q : ℝ) * (((2*a).natAbs : ℝ) + 1)) ≤
            3 * ((2 + Real.log (2 * (((2*a).natAbs : ℝ) + 1))) *
              (Real.sqrt (x : ℝ) * (Real.log (x : ℝ)) ^ 4)) :=
          by linarith only [hinner1, hinner2, hnn]
        have := mul_le_mul_of_nonneg_left hsum_in hC
        linarith only [this]
      linarith only [hb, hmain_q, herr]
    have htele_inv : (∑ q ∈ (Finset.Ioc m₁ m₂).filter Nat.Prime,
          (1 : ℝ) / ((q : ℝ) * ((q : ℝ) - 1))) ≤ 1 / ((m₁ : ℝ) - 1) := by
      have h1 : (∑ q ∈ (Finset.Ioc m₁ m₂).filter Nat.Prime, (1 : ℝ) / ((q : ℝ) * ((q : ℝ) - 1))) ≤
          ∑ q ∈ Finset.Ioc m₁ m₂, (1 : ℝ) / ((q : ℝ) * ((q : ℝ) - 1)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun q hq _ => by
          have : (2 : ℝ) ≤ (q : ℝ) := by
            have := (Finset.mem_Ioc.mp hq).1; exact_mod_cast (show 2 ≤ q by omega)
          have : (0 : ℝ) < (q : ℝ) - 1 := by linarith
          positivity
      refine h1.trans ?_
      by_cases hmn : m₁ ≤ m₂
      · have htele_nat : ∀ a b : ℕ, 2 ≤ a → a ≤ b →
            (∑ q ∈ Finset.Ioc a b, (1 : ℝ) / ((q : ℝ) * ((q : ℝ) - 1))) =
            1 / (a : ℝ) - 1 / (b : ℝ) := by
          intro a b ha hab
          induction b, hab using Nat.le_induction with
          | base => simp
          | succ k hk ih =>
            rw [Finset.sum_Ioc_succ_top hk, ih]
            have hk1 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
            have hk2 : (0 : ℝ) < (k : ℝ) + 1 := by linarith
            push_cast; rw [add_sub_cancel_right]; field_simp; ring
        rw [htele_nat m₁ m₂ (by omega) hmn]
        have hm1R : (2 : ℝ) ≤ (m₁ : ℝ) := by exact_mod_cast (show 2 ≤ m₁ by omega)
        have h3 : 1 / (m₁ : ℝ) ≤ 1 / ((m₁ : ℝ) - 1) :=
          one_div_le_one_div_of_le (by linarith only [hm1R]) (by linarith only [hm1R])
        have hm2_nn : (0 : ℝ) ≤ 1 / (m₂ : ℝ) := by positivity
        linarith only [h3, hm2_nn]
      · rw [Finset.Ioc_eq_empty (by omega), Finset.sum_empty]
        have hm1R : (2 : ℝ) ≤ (m₁ : ℝ) := by exact_mod_cast (show 2 ≤ m₁ by omega)
        have : (0 : ℝ) < (m₁ : ℝ) - 1 := by linarith
        positivity
    have hsum_le : (∑ q ∈ (Finset.Ioc m₁ m₂).filter Nat.Prime, (splitPrimes a q x : ℝ)) ≤
        (primeCountLt x : ℝ) / c * (1 / ((m₁ : ℝ) - 1)) +
        (((Finset.Ioc m₁ m₂).filter Nat.Prime).card : ℝ) *
          (3 * C * (2 + Real.log (2 * (((2*a).natAbs : ℝ) + 1))) *
            (Real.sqrt (x : ℝ) * (Real.log (x : ℝ)) ^ 4)) := by
      have h1 := Finset.sum_le_sum hsplit_le
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at h1
      have h2 : (∑ q ∈ (Finset.Ioc m₁ m₂).filter Nat.Prime,
          (primeCountLt x : ℝ) / (c * (q : ℝ) * ((q : ℝ) - 1))) =
          (primeCountLt x : ℝ) / c *
            ∑ q ∈ (Finset.Ioc m₁ m₂).filter Nat.Prime, (1 : ℝ) / ((q : ℝ) * ((q : ℝ) - 1)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ => by field_simp
      rw [h2] at h1
      nlinarith [mul_le_mul_of_nonneg_left htele_inv
        (show 0 ≤ (primeCountLt x : ℝ) / c by positivity)]
    have hm₁_sub : Real.log (x : ℝ) / 12 ≤ (m₁ : ℝ) - 1 := by
      have := Nat.sub_one_lt_floor (Real.log (x : ℝ) / 6); linarith
    have hpart1 : (1 / c) * (1 / ((m₁ : ℝ) - 1)) ≤ (12 / c) / Real.log (x : ℝ) := by
      have h1 : 1 / ((m₁ : ℝ) - 1) ≤ 1 / (Real.log (x : ℝ) / 12) :=
        one_div_le_one_div_of_le (by positivity) hm₁_sub
      rw [one_div_div] at h1
      calc (1 / c) * (1 / ((m₁ : ℝ) - 1)) ≤ (1 / c) * (12 / Real.log (x : ℝ)) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (12 / c) / Real.log (x : ℝ) := by ring
    have hcard_m₂ : (((Finset.Ioc m₁ m₂).filter Nat.Prime).card : ℝ) ≤
        5 * (m₂ : ℝ) / Real.log (m₂ : ℝ) := by
      have hsub : (Finset.Ioc m₁ m₂).filter Nat.Prime ⊆
          (Finset.Icc 1 m₂).filter Nat.Prime := fun q hq => by
        simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Icc] at hq ⊢
        exact ⟨⟨by omega, hq.1.2⟩, hq.2⟩
      exact (show _ ≤ (((Finset.Icc 1 m₂).filter Nat.Prime).card : ℝ) by
        exact_mod_cast Finset.card_le_card hsub).trans (card_primes_Icc_le_erh (by omega))
    have hm₂_le : (m₂ : ℝ) ≤ ξ₂ := Nat.floor_le (by positivity)
    have hlog_m₂ : Real.log (x : ℝ) / 5 ≤ Real.log (m₂ : ℝ) := by
      have h1 : Real.log (x : ℝ) / 4 < Real.log ξ₂ := by
        linarith [(lt_div_iff₀ hlog_pos).mp hxi2_rat_gt]
      have h2 : ξ₂ / 2 ≤ (m₂ : ℝ) := by have := Nat.sub_one_lt_floor ξ₂; linarith
      have h3 : Real.log ξ₂ - Real.log 2 ≤ Real.log (m₂ : ℝ) := by
        rw [← Real.log_div (by linarith) (by norm_num)]; exact Real.log_le_log (by linarith) h2
      linarith [Real.log_two_lt_d9]
    have hcard_ξ₂ : (((Finset.Ioc m₁ m₂).filter Nat.Prime).card : ℝ) ≤
        25 * Real.sqrt (x : ℝ) / (Real.log (x : ℝ)) ^ 7 := by
      calc (((Finset.Ioc m₁ m₂).filter Nat.Prime).card : ℝ)
          ≤ 5 * (m₂ : ℝ) / Real.log (m₂ : ℝ) := hcard_m₂
        _ ≤ 5 * ξ₂ / (Real.log (x : ℝ) / 5) :=
            div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hm₂_le (by norm_num))
              (by positivity) hlog_m₂
        _ = 25 * Real.sqrt (x : ℝ) / (Real.log (x : ℝ)) ^ 7 := by simp only [ξ₂]; field_simp; ring
    have hE2_num : (((Finset.Ioc m₁ m₂).filter Nat.Prime).card : ℝ) *
        (3 * C * (2 + Real.log (2 * (((2*a).natAbs : ℝ) + 1))) *
          (Real.sqrt (x : ℝ) * (Real.log (x : ℝ)) ^ 4)) ≤
        75 * C * (2 + Real.log (2 * (((2*a).natAbs : ℝ) + 1))) *
          ((x : ℝ) / (Real.log (x : ℝ)) ^ 2) := by
      have hsqx : Real.sqrt (x : ℝ) * Real.sqrt (x : ℝ) = (x : ℝ) := Real.mul_self_sqrt hxpos.le
      have hlog3_ge2 : (Real.log (x : ℝ)) ^ 2 ≤ (Real.log (x : ℝ)) ^ 3 := by
        have : (1 : ℝ) ≤ Real.log (x : ℝ) := by linarith
        nlinarith [sq_nonneg (Real.log (x : ℝ))]
      calc _ ≤ (25 * Real.sqrt (x : ℝ) / (Real.log (x : ℝ)) ^ 7) *
              (3 * C * (2 + Real.log (2 * (((2*a).natAbs : ℝ) + 1))) *
                (Real.sqrt (x : ℝ) * (Real.log (x : ℝ)) ^ 4)) :=
            mul_le_mul_of_nonneg_right hcard_ξ₂ (by positivity)
        _ = 75 * C * (2 + Real.log (2 * (((2*a).natAbs : ℝ) + 1))) *
              ((Real.sqrt (x : ℝ) * Real.sqrt (x : ℝ)) / (Real.log (x : ℝ)) ^ 3) := by
            generalize (2 + Real.log (2 * (((2*a).natAbs : ℝ) + 1))) = Alog
            field_simp; ring
        _ = 75 * C * (2 + Real.log (2 * (((2*a).natAbs : ℝ) + 1))) *
              ((x : ℝ) / (Real.log (x : ℝ)) ^ 3) := by rw [hsqx]
        _ ≤ 75 * C * (2 + Real.log (2 * (((2*a).natAbs : ℝ) + 1))) *
              ((x : ℝ) / (Real.log (x : ℝ)) ^ 2) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact div_le_div_of_nonneg_left hxpos.le (by positivity) hlog3_ge2
    have hpart2 : ((((Finset.Ioc m₁ m₂).filter Nat.Prime).card : ℝ) *
        (3 * C * (2 + Real.log (2 * (((2*a).natAbs : ℝ) + 1))) *
          (Real.sqrt (x : ℝ) * (Real.log (x : ℝ)) ^ 4))) / (primeCountLt x : ℝ) ≤
        300 * C * (2 + Real.log (2 * (((2*a).natAbs : ℝ) + 1))) / Real.log (x : ℝ) := by
      calc _ ≤ (75 * C * (2 + Real.log (2 * (((2*a).natAbs : ℝ) + 1))) *
              ((x : ℝ) / (Real.log (x : ℝ)) ^ 2)) /
              ((1 / 4 : ℝ) * (x : ℝ) / Real.log (x : ℝ)) :=
            div_le_div₀ (by positivity) hE2_num (by positivity) hpi
        _ = 300 * C * (2 + Real.log (2 * (((2*a).natAbs : ℝ) + 1))) / Real.log (x : ℝ) := by
            generalize (2 + Real.log (2 * (((2*a).natAbs : ℝ) + 1))) = Alog
            field_simp; ring
    have hdiv_sum : (∑ q ∈ (Finset.Ioc m₁ m₂).filter Nat.Prime, (splitPrimes a q x : ℝ)) /
        (primeCountLt x : ℝ) ≤
        (1 / c) * (1 / ((m₁ : ℝ) - 1)) +
        ((((Finset.Ioc m₁ m₂).filter Nat.Prime).card : ℝ) *
          (3 * C * (2 + Real.log (2 * (((2*a).natAbs : ℝ) + 1))) *
            (Real.sqrt (x : ℝ) * (Real.log (x : ℝ)) ^ 4))) / (primeCountLt x : ℝ) := by
      rw [div_le_iff₀ hpi_pos, add_mul, div_mul_cancel₀ _ hpi_pos.ne']
      have hmul : (1 / c) * (1 / ((m₁ : ℝ) - 1)) * (primeCountLt x : ℝ) =
          (primeCountLt x : ℝ) / c * (1 / ((m₁ : ℝ) - 1)) := by ring
      rw [hmul]; exact hsum_le
    calc _ ≤ (1 / c) * (1 / ((m₁ : ℝ) - 1)) + _ := hdiv_sum
      _ ≤ (12 / c) / Real.log (x : ℝ) +
          300 * C * (2 + Real.log (2 * (((2*a).natAbs : ℝ) + 1))) / Real.log (x : ℝ) :=
          add_le_add hpart1 hpart2
      _ = K₂ / Real.log (x : ℝ) := by simp only [K₂]; ring

/-- **Polylog Four-Range Hooley Assembly**: proves `primitive a x / primeCountLt x → ρ(a)`
directly from `UniformBound a` (using the `(log x)^6` Range 2/3 cutoff). -/
theorem limit_of_bound {a : ℤ} (ha : 2 < a.natAbs)
    {c : ℝ} (hc : 0 < c)
    (hdeg : ∀ k : ℕ, Squarefree k → c * (k : ℝ) * (Nat.totient k : ℝ) ≤ (kummerDeg 2 k : ℝ))
    (hPoly : UniformBound a) :
    Tendsto (fun x : ℕ => (primitive a x : ℝ) / (primeCountLt x : ℝ))
      atTop (𝓝 (hooleyDensity 2)) := by
  have hbig : 2 ≤ (2*a).natAbs := by rw [Int.natAbs_mul, show (2:ℤ).natAbs = 2 by decide]; omega
  rcases hPoly with ⟨C, hC, hbound⟩
  -- Standard helpers reused from the four-range proof:
  have hlog_inf : Tendsto (fun x : ℕ => Real.log (x : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hinv_log : Tendsto (fun x : ℕ => (1 : ℝ) / Real.log (x : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hlog_inf
  have hpi_atTop : Tendsto (fun x : ℕ => (primeCountLt x : ℝ)) atTop atTop := by
    have hlog_div : Tendsto (fun x : ℕ => Real.log (x : ℝ) / (x : ℝ)) atTop (𝓝 0) := by
      simpa [pow_one, Real.rpow_one] using
        tendsto_log_pow_div_rpow_erh 1 (by norm_num : (0 : ℝ) < 1)
    have hpos : ∀ᶠ x : ℕ in atTop, 0 < Real.log (x : ℝ) / (x : ℝ) := by
      filter_upwards [eventually_ge_atTop 3] with x hx
      have hxR : (3 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
      have : 0 < Real.log (x : ℝ) := Real.log_pos (by linarith)
      positivity
    have hinv := Filter.Tendsto.inv_tendsto_nhdsGT_zero
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlog_div hpos)
    have hcheb : Tendsto (fun x : ℕ => (1 / 4 : ℝ) * (x : ℝ) / Real.log (x : ℝ)) atTop atTop := by
      refine (hinv.atTop_mul_const (by norm_num : (0 : ℝ) < 1 / 4)).congr' ?_
      filter_upwards [eventually_ge_atTop 2] with x _
      simp only [Pi.inv_apply, inv_div]; ring
    exact tendsto_atTop_mono' atTop primeCountLt_ge_chebyshev_erh hcheb
  -- Main term convergence over `primorial ⌊log x / 6⌋₊`:
  have hmain : Tendsto (fun x : ℕ => ∑ k ∈ (primorial ⌊Real.log (x : ℝ) / 6⌋₊).divisors,
        (ArithmeticFunction.moebius k : ℝ) / (kummerDeg 2 k : ℝ))
      atTop (𝓝 (hooleyDensity 2)) := by
    let f : ℕ → ℝ := fun k =>
      if Squarefree k then (ArithmeticFunction.moebius k : ℝ) / (kummerDeg 2 k : ℝ) else 0
    have hf_sum : Summable f := summable_hooleyTerm (a:=2) hc hdeg
    have hnorm : Summable (fun k => ‖f k‖) := hf_sum.norm
    have hm : Tendsto (fun x : ℕ => ⌊Real.log (x : ℝ) / 6⌋₊) atTop atTop :=
      tendsto_nat_floor_atTop.comp (hlog_inf.atTop_div_const (by norm_num))
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hnorm.hasSum.tendsto_sum_nat) (ε / 2) (by linarith)
    obtain ⟨X, hX⟩ := eventually_atTop.mp (hm.eventually_ge_atTop N)
    refine ⟨X, fun x hx => ?_⟩
    rw [Real.dist_eq]
    have hmx : N ≤ ⌊Real.log (x : ℝ) / 6⌋₊ := hX x hx
    have hsqP : Squarefree (primorial ⌊Real.log (x : ℝ) / 6⌋₊) := squarefree_primorial _
    set s := (primorial ⌊Real.log (x : ℝ) / 6⌋₊).divisors ∪ Finset.range N
    have heq : (∑ k ∈ (primorial ⌊Real.log (x : ℝ) / 6⌋₊).divisors,
        (ArithmeticFunction.moebius k : ℝ) / (kummerDeg 2 k : ℝ)) = ∑ k ∈ s, f k := by
      have h1 : (∑ k ∈ (primorial ⌊Real.log (x : ℝ) / 6⌋₊).divisors,
          (ArithmeticFunction.moebius k : ℝ) / (kummerDeg 2 k : ℝ)) =
          ∑ k ∈ (primorial ⌊Real.log (x : ℝ) / 6⌋₊).divisors, f k :=
        Finset.sum_congr rfl fun k hk => by
          have := hsqP.squarefree_of_dvd (Nat.dvd_of_mem_divisors hk); simp [f, this]
      rw [h1]
      refine Finset.sum_subset Finset.subset_union_left fun k hk hnot => ?_
      have hklt : k < N := Finset.mem_range.mp ((Finset.mem_union.mp hk).resolve_left hnot)
      by_cases hksq : Squarefree k
      · exfalso; apply hnot; rw [Nat.mem_divisors]
        exact ⟨dvd_trans hksq.dvd_primorial (primorial_dvd_primorial (by omega)),
          primorial_ne_zero _⟩
      · simp [f, hksq]
    rw [heq]
    have hs : Finset.range N ⊆ s := Finset.subset_union_right
    have hdiff_s :
        |∑ k ∈ s, f k - ∑ k ∈ Finset.range N, f k| ≤ ∑ k ∈ s \ Finset.range N, ‖f k‖ := by
      rw [← Finset.sum_sdiff hs, add_sub_cancel_right]; exact Finset.abs_sum_le_sum_abs _ _
    have hsum_sdiff :
        ∑ k ∈ s \ Finset.range N, ‖f k‖ ≤ (∑' k, ‖f k‖) - ∑ k ∈ Finset.range N, ‖f k‖ := by
      have := hnorm.sum_le_tsum s (fun _ _ => norm_nonneg _)
      rw [← Finset.sum_sdiff hs] at this; linarith
    have hnorm_N : |(∑ k ∈ Finset.range N, ‖f k‖) - ∑' k, ‖f k‖| < ε / 2 := by
      simpa [Real.dist_eq] using hN N le_rfl
    have hnorm_le : (∑' k, ‖f k‖) - ∑ k ∈ Finset.range N, ‖f k‖ < ε / 2 := by
      have := hnorm.sum_le_tsum (Finset.range N) (fun _ _ => norm_nonneg _)
      rw [abs_of_nonpos (by linarith)] at hnorm_N; linarith
    have htsum_N : |∑ k ∈ Finset.range N, f k - hooleyDensity 2| ≤
        (∑' k, ‖f k‖) - ∑ k ∈ Finset.range N, ‖f k‖ := by
      have h1 := hf_sum.sum_add_tsum_nat_add N
      have h2 := hnorm.sum_add_tsum_nat_add N
      have h3 : |∑' k, f (k + N)| ≤ ∑' k, ‖f (k + N)‖ := by
        simpa [Real.norm_eq_abs] using
          norm_tsum_le_tsum_norm (hnorm.comp_injective (add_left_injective N))
      have heq' : ∑ k ∈ Finset.range N, f k - hooleyDensity 2 = -(∑' k, f (k + N)) := by
        change ∑ k ∈ Finset.range N, f k - (∑' k, f k) = -(∑' k, f (k + N)); linarith
      rw [heq', abs_neg]; linarith
    have htri : |∑ k ∈ s, f k - hooleyDensity 2| ≤
        |∑ k ∈ s, f k - ∑ k ∈ Finset.range N, f k| +
          |∑ k ∈ Finset.range N, f k - hooleyDensity 2| := by
      rw [show ∑ k ∈ s, f k - hooleyDensity 2 =
        (∑ k ∈ s, f k - ∑ k ∈ Finset.range N, f k) +
          (∑ k ∈ Finset.range N, f k - hooleyDensity 2) by ring]
      exact abs_add_le _ _
    linarith
  -- Range 1 error (`O((log x)^5 / x^(1/4)) → 0`):
  have hE1 : Tendsto (fun x : ℕ =>
      (∑ k ∈ (primorial ⌊Real.log (x : ℝ) / 6⌋₊).divisors,
        C * (Real.sqrt (x : ℝ) * (Real.log (x : ℝ)) ^ 3 *
              Real.log (2 * (k : ℝ) * (((2*a).natAbs : ℝ) + 1) * (x : ℝ)) +
            Real.log (2 * (k : ℝ) * (((2*a).natAbs : ℝ) + 1)))) / (primeCountLt x : ℝ))
      atTop (𝓝 0) := by
    have hpow := tendsto_log_pow_div_rpow_erh 5 (by norm_num : (0 : ℝ) < 1 / 4)
    set K₁ : ℝ := 12 * C * (2 + Real.log (2 * (((2*a).natAbs : ℝ) + 1)))
    refine squeeze_zero' ?_ ?_ (by simpa using hpow.const_mul K₁ :
        Tendsto (fun x : ℕ => K₁ * ((Real.log (x : ℝ)) ^ 5 / (x : ℝ) ^ (1 / 4 : ℝ))) atTop (𝓝 0))
    · filter_upwards [eventually_ge_atTop 100] with x hx
      have hxR : (100 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
      refine div_nonneg (Finset.sum_nonneg fun k hk => ?_) (Nat.cast_nonneg _)
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.pos_of_mem_divisors hk
      have : 0 ≤ Real.log (x : ℝ) := Real.log_nonneg (by linarith)
      have hA2 : (2 : ℝ) ≤ 2 * (k : ℝ) * (((2*a).natAbs : ℝ) + 1) :=
        by nlinarith [Nat.cast_nonneg (α := ℝ) (2*a).natAbs]
      have : 0 ≤ Real.log (2 * (k : ℝ) * (((2*a).natAbs : ℝ) + 1)) :=
        Real.log_nonneg (by linarith)
      have : 0 ≤ Real.log (2 * (k : ℝ) * (((2*a).natAbs : ℝ) + 1) * (x : ℝ)) :=
        Real.log_nonneg (by nlinarith)
      positivity
    · filter_upwards [eventually_ge_atTop 1000, primeCountLt_ge_chebyshev_erh] with x hx hpi
      have hxR : (1000 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
      have hxpos : (0 : ℝ) < (x : ℝ) := by linarith
      have hlog_ge1 : (1 : ℝ) ≤ Real.log (x : ℝ) :=
        (Real.le_log_iff_exp_le hxpos).mpr (Real.exp_one_lt_d9.le.trans (by linarith))
      have hlog_pos : 0 < Real.log (x : ℝ) := by linarith
      set m := ⌊Real.log (x : ℝ) / 6⌋₊
      have hm_le : (m : ℝ) ≤ Real.log (x : ℝ) / 6 := Nat.floor_le (by positivity)
      have hlog4 : Real.log 4 < 1.5 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num; linarith [Real.log_two_lt_d9]
      have hP_le : (primorial m : ℝ) ≤ (x : ℝ) ^ (1 / 4 : ℝ) := by
        have h1 : (primorial m : ℝ) ≤ (4 : ℝ) ^ m := by exact_mod_cast primorial_le_four_pow m
        have h2 : (4 : ℝ) ^ m = Real.exp ((m : ℝ) * Real.log 4) := by
          rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 4), mul_comm]
        calc (primorial m : ℝ) ≤ Real.exp ((m : ℝ) * Real.log 4) := by rw [← h2]; exact h1
          _ ≤ Real.exp ((1 / 4 : ℝ) * Real.log (x : ℝ)) := Real.exp_le_exp.mpr (by nlinarith)
          _ = (x : ℝ) ^ (1 / 4 : ℝ) := by rw [Real.rpow_def_of_pos hxpos, mul_comm]
      have hP_le_x : (primorial m : ℝ) ≤ (x : ℝ) :=
        hP_le.trans ((Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)).trans
          (le_of_eq (Real.rpow_one _)))
      have hcard_le : ((primorial m).divisors.card : ℝ) ≤ (x : ℝ) ^ (1 / 4 : ℝ) := by
        have hsub : (primorial m).divisors ⊆
            (primorial m).primeFactors.powerset.image (fun s => ∏ p ∈ s, p) := by
          intro d hd; rw [Nat.mem_divisors] at hd; rw [Finset.mem_image]
          exact ⟨d.primeFactors, Finset.mem_powerset.mpr (Nat.primeFactors_mono hd.1 hd.2),
            Nat.prod_primeFactors_of_squarefree ((squarefree_primorial m).squarefree_of_dvd hd.1)⟩
        have hpf : (primorial m).primeFactors.card ≤ m := by
          rw [primeFactors_primorial]
          calc (Nat.primesLE m).card ≤ (Finset.Icc 1 m).card :=
                Finset.card_le_card fun p hp => by
                  have h := Nat.mem_primesLE.mp hp; exact Finset.mem_Icc.mpr ⟨h.2.pos, h.1⟩
            _ = m := by simp
        have hnat : (primorial m).divisors.card ≤ 2 ^ m :=
          (Finset.card_le_card hsub).trans (Finset.card_image_le.trans
            (by rw [Finset.card_powerset]; exact Nat.pow_le_pow_right (by norm_num) hpf))
        have h1 : ((primorial m).divisors.card : ℝ) ≤ (4 : ℝ) ^ m :=
          (show ((primorial m).divisors.card : ℝ) ≤ (2 : ℝ) ^ m by exact_mod_cast hnat).trans
            (pow_le_pow_left₀ (by norm_num) (by norm_num) m)
        have h2 : (4 : ℝ) ^ m = Real.exp ((m : ℝ) * Real.log 4) := by
          rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 4), mul_comm]
        have hcard_le : ((primorial m).divisors.card : ℝ) ≤ Real.exp ((m : ℝ) * Real.log 4) := by
          rw [← h2]; exact h1
        calc ((primorial m).divisors.card : ℝ) ≤ Real.exp ((m : ℝ) * Real.log 4) := hcard_le
          _ ≤ Real.exp ((1 / 4 : ℝ) * Real.log (x : ℝ)) := Real.exp_le_exp.mpr (by nlinarith)
          _ = (x : ℝ) ^ (1 / 4 : ℝ) := by rw [Real.rpow_def_of_pos hxpos, mul_comm]
      have hlogA0 : 0 ≤ Real.log (2 * (((2*a).natAbs : ℝ) + 1)) :=
        Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (2*a).natAbs])
      have hsqrt1 : (1 : ℝ) ≤ Real.sqrt (x : ℝ) := by
        rw [Real.le_sqrt (by norm_num) hxpos.le]; linarith
      have hterm : ∀ k ∈ (primorial m).divisors,
          C * (Real.sqrt (x : ℝ) * (Real.log (x : ℝ)) ^ 3 *
                Real.log (2 * (k : ℝ) * (((2*a).natAbs : ℝ) + 1) * (x : ℝ)) +
              Real.log (2 * (k : ℝ) * (((2*a).natAbs : ℝ) + 1))) ≤
            3 * C * (2 + Real.log (2 * (((2*a).natAbs : ℝ) + 1))) *
              (Real.sqrt (x : ℝ) * (Real.log (x : ℝ)) ^ 4) := by
        intro k hk
        have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.pos_of_mem_divisors hk
        have hkx : (k : ℝ) ≤ (x : ℝ) :=
          (show (k : ℝ) ≤ (primorial m : ℝ) by
            exact_mod_cast Nat.le_of_dvd (primorial_pos m)
              (Nat.dvd_of_mem_divisors hk)).trans hP_le_x
        have hlog2ka : Real.log (2 * (k : ℝ) * (((2*a).natAbs : ℝ) + 1)) ≤
            Real.log (x : ℝ) + Real.log (2 * (((2*a).natAbs : ℝ) + 1)) := by
          rw [show 2 * (k : ℝ) * (((2*a).natAbs : ℝ) + 1) =
                (k : ℝ) * (2 * (((2*a).natAbs : ℝ) + 1)) by ring,
            Real.log_mul (by linarith) (by positivity)]
          linarith [Real.log_le_log (by linarith) hkx]
        have hlog2kax : Real.log (2 * (k : ℝ) * (((2*a).natAbs : ℝ) + 1) * (x : ℝ)) ≤
            2 * Real.log (x : ℝ) + Real.log (2 * (((2*a).natAbs : ℝ) + 1)) := by
          rw [Real.log_mul (by positivity) hxpos.ne']; linarith
        have hlog3_ge1 : (1 : ℝ) ≤ (Real.log (x : ℝ)) ^ 3 := one_le_pow₀ hlog_ge1
        have hlog4_ge1 : (1 : ℝ) ≤ (Real.log (x : ℝ)) ^ 4 := one_le_pow₀ hlog_ge1
        have hSL : (1 : ℝ) ≤ Real.sqrt (x : ℝ) * (Real.log (x : ℝ)) ^ 4 := by nlinarith
        have hSL_log : Real.log (x : ℝ) ≤ Real.sqrt (x : ℝ) * (Real.log (x : ℝ)) ^ 4 := by
          have : Real.log (x : ℝ) ≤ (Real.log (x : ℝ)) ^ 4 := by nlinarith
          nlinarith
        have hinner1 : Real.sqrt (x : ℝ) * (Real.log (x : ℝ)) ^ 3 *
              Real.log (2 * (k : ℝ) * (((2*a).natAbs : ℝ) + 1) * (x : ℝ)) ≤
            (2 + Real.log (2 * (((2*a).natAbs : ℝ) + 1))) *
              (Real.sqrt (x : ℝ) * (Real.log (x : ℝ)) ^ 4) := by
          have h1 : Real.sqrt (x : ℝ) * (Real.log (x : ℝ)) ^ 3 *
                Real.log (2 * (k : ℝ) * (((2*a).natAbs : ℝ) + 1) * (x : ℝ)) ≤
              Real.sqrt (x : ℝ) * (Real.log (x : ℝ)) ^ 3 *
                (2 * Real.log (x : ℝ) + Real.log (2 * (((2*a).natAbs : ℝ) + 1))) :=
            mul_le_mul_of_nonneg_left hlog2kax (by positivity)
          have h2 : (Real.log (x : ℝ)) ^ 3 ≤ (Real.log (x : ℝ)) ^ 4 := by nlinarith
          have h3 : Real.sqrt (x : ℝ) * (Real.log (x : ℝ)) ^ 3 *
                Real.log (2 * (((2*a).natAbs : ℝ) + 1)) ≤
              Real.sqrt (x : ℝ) * (Real.log (x : ℝ)) ^ 4 *
                Real.log (2 * (((2*a).natAbs : ℝ) + 1)) := by gcongr
          linarith
        have hinner2 : Real.log (2 * (k : ℝ) * (((2*a).natAbs : ℝ) + 1)) ≤
            (2 + Real.log (2 * (((2*a).natAbs : ℝ) + 1))) *
              (Real.sqrt (x : ℝ) * (Real.log (x : ℝ)) ^ 4) := by
          have hA_le : Real.log (2 * (((2*a).natAbs : ℝ) + 1)) ≤
              Real.log (2 * (((2*a).natAbs : ℝ) + 1)) * (Real.sqrt (x : ℝ) * (Real.log (x : ℝ)) ^ 4) :=
            le_mul_of_one_le_right hlogA0 hSL
          linarith
        have hsum_in : Real.sqrt (x : ℝ) * (Real.log (x : ℝ)) ^ 3 *
              Real.log (2 * (k : ℝ) * (((2*a).natAbs : ℝ) + 1) * (x : ℝ)) +
            Real.log (2 * (k : ℝ) * (((2*a).natAbs : ℝ) + 1)) ≤
            3 * (2 + Real.log (2 * (((2*a).natAbs : ℝ) + 1))) *
              (Real.sqrt (x : ℝ) * (Real.log (x : ℝ)) ^ 4) := by
          have : 0 ≤ (2 + Real.log (2 * (((2*a).natAbs : ℝ) + 1))) *
              (Real.sqrt (x : ℝ) * (Real.log (x : ℝ)) ^ 4) := by positivity
          linarith
        calc C * _ ≤ C * (3 * (2 + Real.log (2 * (((2*a).natAbs : ℝ) + 1))) *
                (Real.sqrt (x : ℝ) * (Real.log (x : ℝ)) ^ 4)) :=
              mul_le_mul_of_nonneg_left hsum_in hC
          _ = _ := by ring
      have hsum : (∑ k ∈ (primorial m).divisors,
          C * (Real.sqrt (x : ℝ) * (Real.log (x : ℝ)) ^ 3 *
                Real.log (2 * (k : ℝ) * (((2*a).natAbs : ℝ) + 1) * (x : ℝ)) +
              Real.log (2 * (k : ℝ) * (((2*a).natAbs : ℝ) + 1)))) ≤
          (x : ℝ) ^ (1 / 4 : ℝ) *
            (3 * C * (2 + Real.log (2 * (((2*a).natAbs : ℝ) + 1))) *
              (Real.sqrt (x : ℝ) * (Real.log (x : ℝ)) ^ 4)) := by
        calc _ ≤ ∑ _k ∈ (primorial m).divisors, _ := Finset.sum_le_sum hterm
          _ = ((primorial m).divisors.card : ℝ) * _ := by simp
          _ ≤ (x : ℝ) ^ (1 / 4 : ℝ) * _ := mul_le_mul_of_nonneg_right hcard_le (by positivity)
      have hpow_id : (x : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (x : ℝ) / (x : ℝ) =
          ((x : ℝ) ^ (1 / 4 : ℝ))⁻¹ := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add hxpos, show (1 / 4 : ℝ) + 1 / 2 = 3 / 4 by norm_num,
          div_eq_iff hxpos.ne', ← Real.rpow_neg hxpos.le, ← Real.rpow_add_one hxpos.ne']; norm_num
      calc _ ≤ ((x : ℝ) ^ (1 / 4 : ℝ) *
              (3 * C * (2 + Real.log (2 * (((2*a).natAbs : ℝ) + 1))) *
                (Real.sqrt (x : ℝ) * (Real.log (x : ℝ)) ^ 4))) /
              ((1 / 4 : ℝ) * (x : ℝ) / Real.log (x : ℝ)) :=
            div_le_div₀ (by positivity) hsum (by positivity) hpi
        _ = K₁ * ((Real.log (x : ℝ)) ^ 5 *
              ((x : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (x : ℝ) / (x : ℝ))) := by
            generalize (x : ℝ) ^ (1 / 4 : ℝ) = r
            simp only [K₁]; field_simp; ring
        _ = K₁ * ((Real.log (x : ℝ)) ^ 5 / (x : ℝ) ^ (1 / 4 : ℝ)) := by
            rw [hpow_id, ← div_eq_mul_inv (Real.log (x : ℝ) ^ 5)]
  -- Range 2 error (`q ∈ (⌊log x / 6⌋, ⌊√x / (log x)^6⌋]`, `O(1 / log x) → 0`):
  have hE2 := small_tail (a:=a) hc hC hdeg hbound
  -- Range 3 (`middle_tail`) and Range 4 (`O(1 / log x) → 0`):
  have hE3 := middle_tail a
  have hE4 : Tendsto (fun x : ℕ =>
      ((largePrimes a x (Real.sqrt (x : ℝ) * Real.log (x : ℝ))).card : ℝ) /
        (primeCountLt x : ℝ))
      atTop (𝓝 0) := by
    set K₄ : ℝ := 8 * ((Nat.log 2 (2*a).natAbs : ℝ) + 1)
    refine squeeze_zero' ?_ ?_ (by simpa [div_eq_mul_inv] using hinv_log.const_mul K₄ :
        Tendsto (fun x : ℕ => K₄ / Real.log (x : ℝ)) atTop (𝓝 0))
    · filter_upwards [eventually_ge_atTop 2] with x _
      exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    · filter_upwards [eventually_ge_atTop 1000, primeCountLt_ge_chebyshev_erh,
        (tendsto_log_pow_div_rpow_erh 1 (by norm_num : (0 : ℝ) < 1 / 2)).eventually
          (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with x hx hpi hratio
      have hxR : (1000 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
      have hxpos : (0 : ℝ) < (x : ℝ) := by linarith
      have hlog_pos : 0 < Real.log (x : ℝ) := Real.log_pos (by linarith)
      set ξ₃ := Real.sqrt (x : ℝ) * Real.log (x : ℝ)
      have hcard : ((largePrimes a x ξ₃).card : ℝ) ≤
          (⌊(x : ℝ) / ξ₃⌋₊ : ℝ) * ((⌊(x : ℝ) / ξ₃⌋₊ : ℝ) + 1) * ((Nat.log 2 (2*a).natAbs : ℝ) + 1) := by
        exact_mod_cast card_largePrimes_le ha x (by positivity)
      have hM_le : (⌊(x : ℝ) / ξ₃⌋₊ : ℝ) ≤ Real.sqrt (x : ℝ) / Real.log (x : ℝ) := by
        calc (⌊(x : ℝ) / ξ₃⌋₊ : ℝ) ≤ (x : ℝ) / ξ₃ := Nat.floor_le (by positivity)
          _ = Real.sqrt (x : ℝ) / Real.log (x : ℝ) := by
              simp only [ξ₃]
              have hsq := Real.mul_self_sqrt hxpos.le
              field_simp; linarith
      have hratio1 : Real.log (x : ℝ) ≤ Real.sqrt (x : ℝ) := by
        have h1 : Real.log (x : ℝ) / (x : ℝ) ^ (1 / 2 : ℝ) < 1 := by simpa [pow_one] using hratio
        rw [← Real.sqrt_eq_rpow, div_lt_one (Real.sqrt_pos.mpr hxpos)] at h1; exact h1.le
      have hM1 : (1 : ℝ) ≤ Real.sqrt (x : ℝ) / Real.log (x : ℝ) := (one_le_div hlog_pos).mpr hratio1
      have hnum : ((largePrimes a x ξ₃).card : ℝ) ≤
          2 * ((Nat.log 2 (2*a).natAbs : ℝ) + 1) * ((x : ℝ) / (Real.log (x : ℝ)) ^ 2) := by
        have hsq := Real.mul_self_sqrt hxpos.le
        have hprod : (⌊(x : ℝ) / ξ₃⌋₊ : ℝ) * ((⌊(x : ℝ) / ξ₃⌋₊ : ℝ) + 1) ≤
            2 * ((x : ℝ) / (Real.log (x : ℝ)) ^ 2) := by
          calc _ ≤ (Real.sqrt (x : ℝ) / Real.log (x : ℝ)) *
                  (2 * (Real.sqrt (x : ℝ) / Real.log (x : ℝ))) := by gcongr; linarith
            _ = 2 * ((Real.sqrt (x : ℝ) * Real.sqrt (x : ℝ)) / (Real.log (x : ℝ)) ^ 2) := by ring
            _ = 2 * ((x : ℝ) / (Real.log (x : ℝ)) ^ 2) := by rw [hsq]
        have := mul_le_mul_of_nonneg_right hprod
          (show 0 ≤ (Nat.log 2 (2*a).natAbs : ℝ) + 1 by positivity)
        nlinarith
      calc ((largePrimes a x ξ₃).card : ℝ) / (primeCountLt x : ℝ)
          ≤ (2 * ((Nat.log 2 (2*a).natAbs : ℝ) + 1) * ((x : ℝ) / (Real.log (x : ℝ)) ^ 2)) /
              ((1 / 4 : ℝ) * (x : ℝ) / Real.log (x : ℝ)) :=
            div_le_div₀ (by positivity) hnum (by positivity) hpi
        _ = K₄ / Real.log (x : ℝ) := by simp only [K₄]; field_simp; ring
  have hconst : Tendsto (fun x : ℕ => ((2*a).natAbs.primeFactors.card : ℝ) / (primeCountLt x : ℝ))
      atTop (𝓝 0) := tendsto_const_nhds.div_atTop hpi_atTop
  have hlower : Tendsto (fun x : ℕ =>
      (∑ k ∈ (primorial ⌊Real.log (x : ℝ) / 6⌋₊).divisors,
        (ArithmeticFunction.moebius k : ℝ) / (kummerDeg 2 k : ℝ)) -
      (∑ k ∈ (primorial ⌊Real.log (x : ℝ) / 6⌋₊).divisors,
        C * (Real.sqrt (x : ℝ) * (Real.log (x : ℝ)) ^ 3 *
              Real.log (2 * (k : ℝ) * (((2*a).natAbs : ℝ) + 1) * (x : ℝ)) +
            Real.log (2 * (k : ℝ) * (((2*a).natAbs : ℝ) + 1)))) / (primeCountLt x : ℝ) -
      (∑ q ∈ (Finset.Ioc ⌊Real.log (x : ℝ) / 6⌋₊
        ⌊Real.sqrt (x : ℝ) / (Real.log (x : ℝ)) ^ 6⌋₊).filter Nat.Prime,
        (splitPrimes a q x : ℝ)) / (primeCountLt x : ℝ) -
      (∑ q ∈ (Finset.Ioc ⌊Real.sqrt (x : ℝ) / (Real.log (x : ℝ)) ^ 6⌋₊
        ⌊Real.sqrt (x : ℝ) * Real.log (x : ℝ)⌋₊).filter Nat.Prime,
        (splitPrimes a q x : ℝ)) / (primeCountLt x : ℝ) -
      ((largePrimes a x (Real.sqrt (x : ℝ) * Real.log (x : ℝ))).card : ℝ) /
        (primeCountLt x : ℝ))
      atTop (𝓝 (hooleyDensity 2)) := by simpa using (((hmain.sub hE1).sub hE2).sub hE3).sub hE4
  have hupper : Tendsto (fun x : ℕ =>
      (∑ k ∈ (primorial ⌊Real.log (x : ℝ) / 6⌋₊).divisors,
        (ArithmeticFunction.moebius k : ℝ) / (kummerDeg 2 k : ℝ)) +
      (∑ k ∈ (primorial ⌊Real.log (x : ℝ) / 6⌋₊).divisors,
        C * (Real.sqrt (x : ℝ) * (Real.log (x : ℝ)) ^ 3 *
              Real.log (2 * (k : ℝ) * (((2*a).natAbs : ℝ) + 1) * (x : ℝ)) +
            Real.log (2 * (k : ℝ) * (((2*a).natAbs : ℝ) + 1)))) / (primeCountLt x : ℝ) +
      ((2*a).natAbs.primeFactors.card : ℝ) / (primeCountLt x : ℝ))
      atTop (𝓝 (hooleyDensity 2)) := by simpa using (hmain.add hE1).add hconst
  -- Combine lower and upper sieve sandwiches identically to `SieveAssembly.lean`.
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower hupper ?_ ?_
  · filter_upwards [eventually_ge_atTop 100, primeCountLt_ge_chebyshev_erh] with x hx hpi
    have hxR : (100 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
    have hlog_pos : 0 < Real.log (x : ℝ) := Real.log_pos (by linarith)
    have hpi_pos : 0 < (primeCountLt x : ℝ) := lt_of_lt_of_le (by positivity) hpi
    set m₁ := ⌊Real.log (x : ℝ) / 6⌋₊
    set m₂ := ⌊Real.sqrt (x : ℝ) / (Real.log (x : ℝ)) ^ 6⌋₊
    set ξ₃ := Real.sqrt (x : ℝ) * Real.log (x : ℝ)
    set m₃ := ⌊ξ₃⌋₊
    have hbox : sifted a (primorial m₁) x ≤
        primitive a x +
          (∑ q ∈ (Finset.Ioc m₁ m₂).filter Nat.Prime, splitPrimes a q x) +
          (∑ q ∈ (Finset.Ioc m₂ m₃).filter Nat.Prime, splitPrimes a q x) +
          (largePrimes a x ξ₃).card := by
      classical
      set A := (Finset.range x).filter fun p : ℕ =>
        p.Prime ∧ ¬((p : ℤ) ∣ 2*a) ∧ ∀ q ∈ (primorial m₁).primeFactors, ¬ splits a q p
      set B := (Finset.range x).filter fun p : ℕ => p ∈ avoids a
      set R₂ := ((Finset.Ioc m₁ m₂).filter Nat.Prime).biUnion
        (fun q => (Finset.range x).filter fun p : ℕ => splits a q p)
      set R₃ := ((Finset.Ioc m₂ m₃).filter Nat.Prime).biUnion
        (fun q => (Finset.range x).filter fun p : ℕ => splits a q p)
      have hsub : A ⊆ B ∪ R₂ ∪ R₃ ∪ largePrimes a x ξ₃ := by
        intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hpx, hpp, hpa, hno⟩
        by_cases hS : p ∈ avoids a
        · exact Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hpx, hS⟩)))
        · have hex : ∃ q : ℕ, q.Prime ∧ splits a q p := by
            by_contra hall; push Not at hall
            exact hS ((avoid_iff hpp hpa).mpr hall)
          rcases hex with ⟨q, hqp, hqsp⟩
          have hqm₁ : m₁ < q := by
            by_contra hle; push Not at hle
            exact hno q (by rw [primeFactors_primorial, Nat.mem_primesLE]; exact ⟨hle, hqp⟩) hqsp
          by_cases hqm₂ : q ≤ m₂
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_biUnion.mpr ⟨q,
                Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hqm₁, hqm₂⟩, hqp⟩,
                Finset.mem_filter.mpr ⟨hpx, hqsp⟩⟩)))
          · by_cases hqm₃ : q ≤ m₃
            · exact Finset.mem_union_left _ (Finset.mem_union_right _
                (Finset.mem_biUnion.mpr ⟨q,
                  Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, hqm₃⟩, hqp⟩,
                  Finset.mem_filter.mpr ⟨hpx, hqsp⟩⟩))
            · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hpx, q, hqp, ?_, hqsp⟩)
              have hqgt : (m₃ : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast (show m₃ + 1 ≤ q by omega)
              linarith [Nat.lt_floor_add_one ξ₃]
      have h1 : A.card ≤ B.card + R₂.card + R₃.card + (largePrimes a x ξ₃).card := by
        have := Finset.card_le_card hsub
        have := Finset.card_union_le (B ∪ R₂ ∪ R₃) (largePrimes a x ξ₃)
        have := Finset.card_union_le (B ∪ R₂) R₃
        have := Finset.card_union_le B R₂
        omega
      have hR₂ : R₂.card ≤ ∑ q ∈ (Finset.Ioc m₁ m₂).filter Nat.Prime, splitPrimes a q x :=
        Finset.card_biUnion_le
      have hR₃ : R₃.card ≤ ∑ q ∈ (Finset.Ioc m₂ m₃).filter Nat.Prime, splitPrimes a q x :=
        Finset.card_biUnion_le
      change A.card ≤ B.card + _ + _ + _
      omega
    have hboxR : (sifted a (primorial m₁) x : ℝ) ≤
        (primitive a x : ℝ) +
          (∑ q ∈ (Finset.Ioc m₁ m₂).filter Nat.Prime, (splitPrimes a q x : ℝ)) +
          (∑ q ∈ (Finset.Ioc m₂ m₃).filter Nat.Prime, (splitPrimes a q x : ℝ)) +
          ((largePrimes a x ξ₃).card : ℝ) := by exact_mod_cast hbox
    have hsift := inclusion_exclusion a (squarefree_primorial m₁) x
    have hdiff : |(sifted a (primorial m₁) x : ℝ) -
        (primeCountLt x : ℝ) * ∑ k ∈ (primorial m₁).divisors,
          (ArithmeticFunction.moebius k : ℝ) / (kummerDeg 2 k : ℝ)| ≤
        ∑ k ∈ (primorial m₁).divisors,
          C * (Real.sqrt (x : ℝ) * (Real.log (x : ℝ)) ^ 3 *
                Real.log (2 * (k : ℝ) * (((2*a).natAbs : ℝ) + 1) * (x : ℝ)) +
              Real.log (2 * (k : ℝ) * (((2*a).natAbs : ℝ) + 1))) := by
      rw [hsift, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk => ?_)
      have hksq : Squarefree k :=
        (squarefree_primorial m₁).squarefree_of_dvd (Nat.dvd_of_mem_divisors hk)
      rw [show (ArithmeticFunction.moebius k : ℝ) * (splitPrimes a k x : ℝ) -
          (primeCountLt x : ℝ) * ((ArithmeticFunction.moebius k : ℝ) / (kummerDeg 2 k : ℝ)) =
          (ArithmeticFunction.moebius k : ℝ) *
            ((splitPrimes a k x : ℝ) - (primeCountLt x : ℝ) / (kummerDeg 2 k : ℝ)) by ring, abs_mul]
      have hmu : |(ArithmeticFunction.moebius k : ℝ)| ≤ 1 := by
        exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := k)
      exact (mul_le_mul hmu (hbound k hksq x (by omega)) (abs_nonneg _) zero_le_one).trans
        (by rw [one_mul])
    have hsift_ge := (abs_sub_le_iff.mp hdiff).2
    have hdiv : (∑ k ∈ (primorial m₁).divisors,
          (ArithmeticFunction.moebius k : ℝ) / (kummerDeg 2 k : ℝ)) -
        (∑ k ∈ (primorial m₁).divisors,
          C * (Real.sqrt (x : ℝ) * (Real.log (x : ℝ)) ^ 3 *
                Real.log (2 * (k : ℝ) * (((2*a).natAbs : ℝ) + 1) * (x : ℝ)) +
              Real.log (2 * (k : ℝ) * (((2*a).natAbs : ℝ) + 1)))) / (primeCountLt x : ℝ) ≤
        (sifted a (primorial m₁) x : ℝ) / (primeCountLt x : ℝ) := by
      rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hpi_pos]; linarith
    have hbox_div : (sifted a (primorial m₁) x : ℝ) / (primeCountLt x : ℝ) ≤
        (primitive a x : ℝ) / (primeCountLt x : ℝ) +
          (∑ q ∈ (Finset.Ioc m₁ m₂).filter Nat.Prime,
            (splitPrimes a q x : ℝ)) / (primeCountLt x : ℝ) +
          (∑ q ∈ (Finset.Ioc m₂ m₃).filter Nat.Prime,
            (splitPrimes a q x : ℝ)) / (primeCountLt x : ℝ) +
          ((largePrimes a x ξ₃).card : ℝ) / (primeCountLt x : ℝ) := by
      rw [← add_div, ← add_div, ← add_div]; exact div_le_div_of_nonneg_right hboxR hpi_pos.le
    linarith
  · filter_upwards [eventually_ge_atTop 100, primeCountLt_ge_chebyshev_erh] with x hx hpi
    have hxR : (100 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
    have hlog_pos : 0 < Real.log (x : ℝ) := Real.log_pos (by linarith)
    have hpi_pos : 0 < (primeCountLt x : ℝ) := lt_of_lt_of_le (by positivity) hpi
    set m₁ := ⌊Real.log (x : ℝ) / 6⌋₊
    have hup_nat :
        primitive a x ≤ sifted a (primorial m₁) x + (2*a).natAbs.primeFactors.card := by
      classical
      have hsub : ((Finset.range x).filter fun p : ℕ => p ∈ avoids a) ⊆
          ((Finset.range x).filter fun p : ℕ =>
            p.Prime ∧ ¬((p : ℤ) ∣ 2*a) ∧ ∀ q ∈ (primorial m₁).primeFactors, ¬ splits a q p) ∪
          (2*a).natAbs.primeFactors := by
        intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hpx, hS⟩
        by_cases hpa : (p : ℤ) ∣ 2*a
        · exact Finset.mem_union_right _
            (Nat.mem_primeFactors.mpr ⟨hS.1, Int.ofNat_dvd_left.mp hpa, by omega⟩)
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hpx, hS.1, hpa, fun q hq =>
            (avoid_iff hS.1 hpa).mp hS q
              (Nat.prime_of_mem_primeFactors hq)⟩)
      exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hup : (primitive a x : ℝ) ≤
        (sifted a (primorial m₁) x : ℝ) + ((2*a).natAbs.primeFactors.card : ℝ) := by
      exact_mod_cast hup_nat
    have hsift := inclusion_exclusion a (squarefree_primorial m₁) x
    have hdiff : |(sifted a (primorial m₁) x : ℝ) -
        (primeCountLt x : ℝ) * ∑ k ∈ (primorial m₁).divisors,
          (ArithmeticFunction.moebius k : ℝ) / (kummerDeg 2 k : ℝ)| ≤
        ∑ k ∈ (primorial m₁).divisors,
          C * (Real.sqrt (x : ℝ) * (Real.log (x : ℝ)) ^ 3 *
                Real.log (2 * (k : ℝ) * (((2*a).natAbs : ℝ) + 1) * (x : ℝ)) +
              Real.log (2 * (k : ℝ) * (((2*a).natAbs : ℝ) + 1))) := by
      rw [hsift, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk => ?_)
      have hksq : Squarefree k :=
        (squarefree_primorial m₁).squarefree_of_dvd (Nat.dvd_of_mem_divisors hk)
      rw [show (ArithmeticFunction.moebius k : ℝ) * (splitPrimes a k x : ℝ) -
          (primeCountLt x : ℝ) * ((ArithmeticFunction.moebius k : ℝ) / (kummerDeg 2 k : ℝ)) =
          (ArithmeticFunction.moebius k : ℝ) *
            ((splitPrimes a k x : ℝ) - (primeCountLt x : ℝ) / (kummerDeg 2 k : ℝ)) by ring, abs_mul]
      have hmu : |(ArithmeticFunction.moebius k : ℝ)| ≤ 1 := by
        exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := k)
      exact (mul_le_mul hmu (hbound k hksq x (by omega)) (abs_nonneg _) zero_le_one).trans
        (by rw [one_mul])
    have hsift_le := (abs_sub_le_iff.mp hdiff).1
    rw [div_le_iff₀ hpi_pos, add_mul, add_mul, div_mul_cancel₀ _ hpi_pos.ne',
      div_mul_cancel₀ _ hpi_pos.ne']
    linarith

theorem density {a : ℤ} (h : Eligible a)
    (erh : ∀ b : ℤ, ∀ j : ℕ, Squarefree j → ERH.ExtendedRiemannHypothesis (KummerField b j)) :
    Tendsto (fun x : ℕ => (primitive a x : ℝ) / (primeCountLt x : ℝ))
      atTop (𝓝 ArtinLayerA.ArtinConstant) := by
  rw [← density_two]
  refine limit_of_bound h.size (c:=1) (by norm_num) ?_ (uniform h erh)
  intro k hk
  rw [reference hk, Nat.cast_mul, one_mul, mul_comm]

#print axioms density

end
end NumberTheory.PrimitiveRoots.Radicals
