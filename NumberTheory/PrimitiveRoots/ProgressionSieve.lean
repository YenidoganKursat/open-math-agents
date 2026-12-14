module
public import NumberTheory.PrimitiveRoots.PrimeWeights
import all FormalConjecturesProofs.Artin.SieveAssembly
import all FormalConjecturesProofs.Artin.ERHReduction

/-! # Controlling the discarded tail

For fixed cutoff the global sieve has a density given by a finite
Möbius sum. Its difference from the unrestricted primitive root count
bounds the error on every individual progression.
-/

@[expose] public section
open ArtinLayerA ArtinLayerB Filter Topology
open scoped Classical

namespace NumberTheory.PrimitiveRoots.Progressions
noncomputable section

variable {a : ℤ}

theorem PowerFree.nsq (h : PowerFree a) : ¬IsSquare a := by
  rintro ⟨t,e⟩
  exact h ⟨t,2,by decide,e.trans (sq t).symm⟩

private theorem fixed_error {x B C p : ℝ} (hx : 1 < x) (hb : 0 < B)
    (hxB : B ≤ x) (hc : 0 ≤ C) (hp : (1/4:ℝ) * x / Real.log x ≤ p)
    {y : ℝ} (hy : |y| ≤ C * (Real.sqrt x * Real.log x ^ 3 *
      Real.log (B * x) + Real.log B)) :
    |y| / p ≤ 8*C * (Real.log x ^ 5 / Real.sqrt x) +
      4*C*Real.log B * (Real.log x / x) := by
  have hx0 : 0 < x := lt_trans zero_lt_one hx
  have hl := Real.log_pos hx
  have hlB : Real.log (B*x) ≤ 2*Real.log x := by
    rw [Real.log_mul hb.ne' hx0.ne', two_mul]
    exact add_le_add_left (Real.log_le_log hb hxB) _
  calc
    _ ≤ |y| / ((1/4:ℝ) * x / Real.log x) :=
      div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) hp
    _ ≤ C * (Real.sqrt x * Real.log x ^ 3 * (2*Real.log x) + Real.log B) /
        ((1/4:ℝ) * x / Real.log x) := by
      gcongr
      exact hy.trans (by gcongr)
    _ = _ := by
      have hq := Real.sqrt_pos.2 hx0
      field_simp
      ring_nf
      rw [Real.sq_sqrt hx0.le]
      ring

theorem fixed_splitting (ha : PowerFree a)
    (erh : ∀ k, Squarefree k → ERH.ExtendedRiemannHypothesis (KummerField a k))
    {k : ℕ} (hk : Squarefree k) :
    Tendsto (fun x => (splitCount a k x : ℝ) / primeCountLt x)
      atTop (𝓝 (1 / (kummerDeg a k : ℝ))) := by
  obtain ⟨C,hC,h⟩ := hooleySplittingBoundPoly_of_completed ha.ne erh
    (fun k _ => exists_hasCompletedDedekindZeta (KummerField a k))
  let B := 2 * (k:ℝ) * ((a.natAbs:ℝ) + 1)
  have hb : 0 < B := by have h0 := Nat.pos_of_ne_zero hk.ne_zero; unfold B; positivity
  have l₁ : Tendsto (fun x : ℕ => Real.log (x:ℝ) ^ 5 / Real.sqrt x) atTop (𝓝 0) := by
    simpa only [Real.sqrt_eq_rpow] using
      tendsto_log_pow_div_rpow_erh 5 (by norm_num : (0:ℝ) < 1/2)
  have l₂ : Tendsto (fun x : ℕ => Real.log (x:ℝ) / x) atTop (𝓝 0) := by
    simpa only [pow_one,Real.rpow_one] using
      tendsto_log_pow_div_rpow_erh 1 (by norm_num : (0:ℝ) < 1)
  have lim := (l₁.const_mul (8*C)).add (l₂.const_mul (4*C*Real.log B))
  rw [mul_zero,mul_zero,add_zero] at lim
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun x => norm_nonneg _) ?_ lim
  filter_upwards [eventually_ge_atTop 2, primeCountLt_ge_chebyshev_erh,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop B)]
    with x hx hp hxB
  have hx' : (1:ℝ) < x := by exact_mod_cast (show 1 < x by omega)
  have hl := Real.log_pos hx'
  have xp : (0:ℝ) < x := by linarith
  have pp : (0:ℝ) < primeCountLt x := lt_of_lt_of_le (by positivity) hp
  have sub (y d p : ℝ) (hp' : p ≠ 0) : y / p - 1 / d = (y - p / d) / p := by
    rw [sub_div, div_right_comm p d p, div_self hp']
  rw [Real.norm_eq_abs, sub _ _ _ pp.ne', abs_div, abs_of_pos pp]
  exact fixed_error hx' hb hxB hC hp (h k hk x hx)

def cutoffDensity (a : ℤ) (X : ℕ) : ℝ :=
  ∑ k ∈ (primorial X).divisors, (ArithmeticFunction.moebius k : ℝ) / kummerDeg a k

theorem cutoff_limit (ha : PowerFree a) (hne : a ≠ -1) :
    Tendsto (cutoffDensity a) atTop (𝓝 (hooleyDensity a)) := by
  obtain ⟨c,hc,hdeg⟩ := kummerDeg_ge_of_not_isSquare_ne_neg_one ha.nsq hne
  exact tendsto_mainTerm_primorial hc hdeg (m := id) tendsto_id

theorem fixed_sieve (ha : PowerFree a)
    (erh : ∀ k, Squarefree k → ERH.ExtendedRiemannHypothesis (KummerField a k)) (X : ℕ) :
    Tendsto (fun x => (siftedCount a (primorial X) x : ℝ) / primeCountLt x)
      atTop (𝓝 (cutoffDensity a X)) := by
  simp only [siftedCount_eq_sum_moebius_splitCount a (squarefree_primorial X),
    Finset.sum_div,cutoffDensity]
  apply tendsto_finsetSum
  intro k hk
  have h := (squarefree_primorial X).squarefree_of_dvd (Nat.mem_divisors.mp hk).1
  simpa only [← mul_div_assoc,mul_one] using
    (fixed_splitting ha erh h).const_mul (ArithmeticFunction.moebius k : ℝ)

theorem unrestricted (ha : PowerFree a) (hne : a ≠ -1)
    (erh : ∀ k, Squarefree k → ERH.ExtendedRiemannHypothesis (KummerField a k)) :
    Tendsto (fun x => (primRootCount a x : ℝ) / primeCountLt x)
      atTop (𝓝 (hooleyDensity a)) := by
  simpa only [Set.HasDensity, partialDensity_S_primes_eq] using
    ArtinERH.artin_hasDensity_of_ERH ha.nsq hne erh

#print axioms fixed_sieve
#print axioms cutoff_limit
#print axioms unrestricted

end
end NumberTheory.PrimitiveRoots.Progressions
