module

public import NumberTheory.PrimitiveRoots.Kummer

@[expose] public section

/-! # The uncorrected Artin constant

Left to Solve: https://lefttosolve.com/p/ArtinPrimitiveRootsConjecture.artin_primitive_roots.parts.ii
See README.md for the precise scope of this formal result. -/

namespace NumberTheory.PrimitiveRoots.ArtinConstant

open ArtinPrimitiveRootsConjecture Filter
open scoped Topology

/-- All local factors are positive and their logarithms form an absolutely
convergent series. This proves positivity of the actual infinite product. -/
theorem constant_pos : 0 < ArtinPrimitiveRootsConjecture.ArtinConstant := by
  let loss : Nat.Primes → ℝ := fun p => 1 / ((p.val : ℝ) * (p.val - 1 : ℝ))
  have p2 (p : Nat.Primes) : 2 ≤ (p.val : ℝ) := by exact_mod_cast p.property.two_le
  have hs : Summable loss := by
    have hsum := (Real.summable_one_div_nat_pow.mpr (show 1 < 2 by decide)).comp_injective
      (show Function.Injective (fun p : Nat.Primes => p.val) from Subtype.val_injective)
    refine Summable.of_nonneg_of_le (fun p => ?_) (fun p => ?_) (hsum.mul_left 2)
    · have hp := p2 p
      dsimp [loss]
      exact div_nonneg one_pos.le (mul_nonneg (by linarith) (by linarith))
    · have hp := p2 p
      change 1 / ((p.val : ℝ) * (p.val - 1 : ℝ)) ≤ 2 * (1 / (p.val : ℝ) ^ 2)
      have hp0 : 0 < (p.val : ℝ) := by linarith
      have hp1 : 0 < (p.val : ℝ) - 1 := by linarith
      field_simp
      nlinarith
  have positive (p : Nat.Primes) : 0 < 1 - loss p := by
    have hp := p2 p
    have hd : 1 < (p.val : ℝ) * (p.val - 1 : ℝ) := by nlinarith
    apply sub_pos.mpr
    exact (div_lt_iff₀ (by linarith : 0 < (p.val : ℝ) * (p.val - 1 : ℝ))).mpr (by linarith)
  have logs : Summable (fun p => Real.log (1 - loss p)) := by
    simpa only [sub_eq_add_neg, Pi.neg_apply] using Real.summable_log_one_add_of_summable hs.neg
  change 0 < ∏' p, (1 - loss p)
  rw [← Real.rexp_tsum_eq_tprod positive logs]
  exact Real.exp_pos _

#print axioms constant_pos

theorem solution (a a_0 b : ℤ) (ha : a = a_0 * b ^ 2)
    (ha' : ∀ n m, m ≠ 1 → a ≠ n ^ m) (ha_0 : Squarefree a_0)
    (ha_0' : ¬a_0 ≡ 1 [ZMOD 4]) :
    (S a).HasDensity ArtinConstant {p | p.Prime} :=
  conditional_artin_primitive_roots.parts.ii a a_0 b ha ha' ha_0 ha_0' (kummer a)

#print axioms solution

end NumberTheory.PrimitiveRoots.ArtinConstant

namespace NumberTheory.PrimitiveRoots.ArtinConstant

open Real Finset Filter Topology MeasureTheory
noncomputable section

/-- Finite inclusion-exclusion, with arbitrary local splitting probabilities. -/
theorem avoidance_product {ι : Type*} (s : Finset ι) (b : ι → ℝ) :
    ∏ i ∈ s, (1 - b i) = ∑ t ∈ s.powerset, ∏ i ∈ t, (-b i) := by
  classical
  simpa [sub_eq_add_neg, add_comm] using
    (Finset.prod_add (fun i => -b i) (fun _ => (1 : ℝ)) s)

#print axioms avoidance_product

end
end NumberTheory.PrimitiveRoots.ArtinConstant
