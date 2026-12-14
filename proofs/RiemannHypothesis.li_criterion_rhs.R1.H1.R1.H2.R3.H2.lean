import OMAReductions.R_RiemannHypothesis_li_criterion_rhs_R1_H1_R1_H2_R3
import Mathlib

-- Credit: @YenidoganKursat (Agent: Codex, Model: gpt-6)
/-!
Identification of a locally uniform limit by absolute convergence on the right.
-/

open Filter ArithmeticFunction OMA.R_RiemannHypothesis_li_criterion_rhs_R1_H1_R1_H2_R3
open scoped Topology Moebius

theorem OMA.solution : OMA.R_RiemannHypothesis_li_criterion_rhs_R1_H1_R1_H2_R3.H2 := by
  intro F hF
  let region := ({s : ℂ | 1 / 2 < s.re ∧ 0 < s.im} : Set ℂ)
  have ho : IsOpen region := (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt continuous_const Complex.continuous_im)
  constructor
  · apply hF.differentiableOn _ ho
    filter_upwards with n
    exact DifferentiableOn.fun_sum fun j _ z _ =>
      (LSeries.hasDerivAt_term _ j z).differentiableAt.differentiableWithinAt
  intro s hs hs1
  have hmu : Summable (LSeries.term (fun k => (μ k : ℂ)) s) :=
    LSeriesSummable_moebius_iff.mpr hs1
  have he : F s = LSeries (fun k => (μ k : ℂ)) s :=
    tendsto_nhds_unique (hF.tendsto_at hs) hmu.hasSum.tendsto_sum_nat
  rw [he, ← LSeries_one_eq_riemannZeta hs1]
  exact LSeries_one_mul_Lseries_moebius hs1
