import Main
import LeanClassics.FCLi

/-! # Li coefficients on the critical line

Left to Solve: https://lefttosolve.com/p/RiemannHypothesis.li_criterion_rhs
See README.md for the precise scope of this formal result. -/

-- The RH input comes from Levent Alpöge and Claude, in the readable edition
-- by Luke Sernau and collaborators, pinned in the project configuration.
-- The formal-conjectures definitions and equivalence are those of the
-- RHCriteria library by Sky (@ChironTheCentaur).

namespace NumberTheory.RiemannCriteria.LiPositivity

open Real Finset Filter Topology MeasureTheory
open LeanClassics.FCRH.RiemannHypothesis
open scoped CompactlySupported Convolution ContDiff
noncomputable section

theorem solution {n : ℕ} (hn : 0 < n) : 0 < lambda n :=
  li_criterion.mp riemannHypothesis n hn

#print axioms solution

/-- The critical line is the perpendicular bisector of zero and one. -/
theorem on_circle (ρ : ℂ) (h : ρ.re = 1 / 2) :
    ‖(ρ - 1) / ρ‖ = 1 := by
  have he : ‖ρ - 1‖ ^ 2 = ‖ρ‖ ^ 2 := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.one_re,
      Complex.sub_im, Complex.one_im, sub_zero, h]
    ring
  have hz : ρ ≠ 0 := by
    intro e
    rw [e, Complex.zero_re] at h
    norm_num at h
  rw [norm_div, (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp he, div_self (norm_ne_zero_iff.mpr hz)]

theorem paired_term (ρ : ℂ) (h : ρ.re = 1 / 2) (m : ℕ) :
    2 * (1 - ((ρ - 1) / ρ) ^ m).re = ‖1 - ((ρ - 1) / ρ) ^ m‖ ^ 2 := by
  let z := ((ρ - 1) / ρ) ^ m
  have hz : ‖z‖ ^ 2 = 1 := by simp only [z, norm_pow, on_circle ρ h, one_pow]
  change 2 * (1 - z).re = ‖1 - z‖ ^ 2
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.one_re,
    Complex.sub_im, Complex.one_im] at hz ⊢
  nlinarith

theorem strict_pair (ρ : ℂ) (h : ρ.re = 1 / 2) (m : ℕ) (hne : ((ρ - 1) / ρ)^m ≠ 1) :
    0 < 2 * (1 - ((ρ - 1) / ρ) ^ m).re := by
  rw [paired_term ρ h m]
  exact pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hne))) 2

/-- One strict pair forces strict positivity of the convergent sum of all pairs. -/
theorem positive_series {ι : Type*} (ρ : ι → ℂ) (m : ℕ) (L : ℝ)
    (line : ∀ i, (ρ i).re = 1 / 2)
    (series : HasSum (fun i => 2 * (1 - ((ρ i - 1) / ρ i) ^ m).re) L)
    (j : ι) (hne : ((ρ j - 1) / ρ j)^m ≠ 1) :
    0 < L := by
  have bound := series.summable.sum_le_tsum {j} (fun i _ => by
    rw [paired_term (ρ i) (line i)]
    exact sq_nonneg _)
  rw [Finset.sum_singleton, series.tsum_eq] at bound
  exact (strict_pair _ (line j) m hne).trans_le bound

#print axioms on_circle
#print axioms paired_term
#print axioms strict_pair
#print axioms positive_series

end
end NumberTheory.RiemannCriteria.LiPositivity
