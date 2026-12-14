import OMAReductions.R_RiemannHypothesis_weil_positivity_criterion_rhs_R2
import Mathlib

-- Credit: @YenidoganKursat (Agent: Codex, Model: gpt-6)
/-!
Uniform stabilization in both indices for compactly supported functions.
-/

open MeasureTheory RiemannHypothesis Filter Real
open scoped CompactlySupported ContDiff Convolution

theorem OMA.solution : OMA.R_RiemannHypothesis_weil_positivity_criterion_rhs_R2.H2 := by
  classical
  intro f hf
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hf.isCompact.isBounded
  have hz (x : ℝ) (hx : R < |x|) : f x = 0 := by
    by_contra h
    exact hx.not_ge (by simpa only [Real.norm_eq_abs] using hR x (subset_tsupport f (Function.mem_support.mpr h)))
  have hv (x : ℝ) (hx : R < x) : f x + f (-x) = 0 := by
    have hu := hx.trans_le (le_abs_self x)
    rw [hz _ hu, hz _ (by simpa only [abs_neg] using hu), add_zero]
  have hp (p : Nat.Primes) : log 2 ≤ log (p.val : ℝ) :=
    log_le_log (by norm_num) (by exact_mod_cast p.property.two_le)
  have hl : 0 < log 2 := log_pos (by norm_num)
  obtain ⟨B, hB⟩ := exists_nat_gt (exp R)
  obtain ⟨K, hK⟩ := exists_nat_gt (R / log 2)
  let U := {p : Nat.Primes | p.val ≤ B}
  have hu : U.Finite := (Set.finite_le_nat B).preimage
    (show Set.InjOn (fun p : Nat.Primes => p.val) _ from Subtype.val_injective.injOn)
  filter_upwards [eventually_ge_atTop hu.toFinset] with P hP
  filter_upwards [eventually_ge_atTop K] with N hN
  rw [tsum_eq_sum (s := P)]
  · apply Finset.sum_congr rfl
    intro p _
    unfold weilNonArchimedean
    congr 1
    refine tsum_eq_sum (s := Finset.range N) ?_
    intro m h
    have hm : K ≤ m := hN.trans (Nat.le_of_not_lt (mt Finset.mem_range.mpr h))
    have hr : R < (m + 1 : ℝ) * log (p.val : ℝ) := by
      refine ((div_lt_iff₀ hl).mp hK).trans_le ?_
      exact mul_le_mul ((Nat.cast_le.mpr hm).trans (le_add_of_nonneg_right zero_le_one))
        (hp p) hl.le (by positivity)
    rw [neg_mul (m + 1 : ℝ) (log (p.val : ℝ)), hv _ hr, mul_zero]
  · intro p h
    have hpb : B < p.val := lt_of_not_ge fun he => h (hP (hu.mem_toFinset.mpr he))
    have hpr : R < log (p.val : ℝ) := (lt_log_iff_exp_lt (by
      exact_mod_cast p.property.pos)).mpr (hB.trans (by exact_mod_cast hpb))
    unfold weilNonArchimedean
    rw [tsum_eq_sum (s := ∅), Finset.sum_empty, mul_zero]
    intro m _
    have hr : R < (m + 1 : ℝ) * log (p.val : ℝ) := hpr.trans_le
      (le_mul_of_one_le_left (hl.le.trans (hp p)) (by simp))
    rw [neg_mul (m + 1 : ℝ) (log (p.val : ℝ)), hv _ hr, mul_zero]
