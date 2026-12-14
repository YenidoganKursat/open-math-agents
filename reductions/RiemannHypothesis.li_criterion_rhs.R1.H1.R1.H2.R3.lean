import OMAReductions.R_RiemannHypothesis_li_criterion_rhs_R1_H1_R1
import Mathlib

-- Credit: @YenidoganKursat (Agent: Codex, Model: gpt-6)
/-!
A Möbius-polynomial criterion for the right half of the upper strip.

The upper half-plane excludes the pole at 1. Continue the product identity
from absolute convergence across this connected region. The remaining
analytic estimate is locally uniform convergence, with no reference to zeros.
-/

namespace OMA.R_RiemannHypothesis_li_criterion_rhs_R1_H1_R1_H2_R3

open Filter ArithmeticFunction
open scoped Topology Moebius

/-- Compact convergence of the ordinary Möbius Dirichlet polynomials. -/
def H1 : Prop := ∃ F : ℂ → ℂ, TendstoLocallyUniformlyOn (fun (n : ℕ) (s : ℂ) => ∑ j ∈ Finset.range n, LSeries.term (fun k => (μ k : ℂ)) s j) F atTop ({s : ℂ | 1 / 2 < s.re ∧ 0 < s.im} : Set ℂ)

/-- Identification on the domain of absolute convergence and holomorphy on the full ({s : ℂ | 1 / 2 < s.re ∧ 0 < s.im} : Set ℂ). -/
def H2 : Prop := ∀ F : ℂ → ℂ, TendstoLocallyUniformlyOn (fun (n : ℕ) (s : ℂ) => ∑ j ∈ Finset.range n, LSeries.term (fun k => (μ k : ℂ)) s j) F atTop ({s : ℂ | 1 / 2 < s.re ∧ 0 < s.im} : Set ℂ) →
    DifferentiableOn ℂ F ({s : ℂ | 1 / 2 < s.re ∧ 0 < s.im} : Set ℂ) ∧ ∀ s ∈ ({s : ℂ | 1 / 2 < s.re ∧ 0 < s.im} : Set ℂ), 1 < s.re → riemannZeta s * F s = 1

theorem main : H1 → H2 → OMA.R_RiemannHypothesis_li_criterion_rhs_R1_H1_R1.H2 := by
  rintro ⟨F, hF⟩ hid s hsr _ hsi hz
  let region := ({s : ℂ | 1 / 2 < s.re ∧ 0 < s.im} : Set ℂ)
  obtain ⟨hd, he⟩ := hid F hF
  have ho : IsOpen region := (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt continuous_const Complex.continuous_im)
  have hc : Convex ℝ region := (convex_halfSpace_gt Complex.reLm.isLinear (1 / 2)).inter
    (convex_halfSpace_gt Complex.imLm.isLinear 0)
  have hzeta : DifferentiableOn ℂ riemannZeta region := by
    intro z hz
    apply (differentiableAt_riemannZeta _).differentiableWithinAt
    intro h
    exact (ne_of_gt hz.2) (by simp [h])
  let w : ℂ := 2 + Complex.I
  have hw : w ∈ region := by norm_num [region, w]
  have ht : 1 < w.re := by norm_num [w]
  have hall : (fun z => riemannZeta z * F z) =ᶠ[𝓝 w] (fun _ => (1 : ℂ)) := by
    filter_upwards [ho.mem_nhds hw, Complex.continuous_re.continuousAt.eventually
      (lt_mem_nhds ht)] with z hzr hz1
    exact he z hzr hz1
  have hs := ((hzeta.fun_mul hd).analyticOnNhd ho).eqOn_of_preconnected_of_eventuallyEq
    analyticOnNhd_const hc.isPreconnected hw hall (show s ∈ region from ⟨hsr, hsi⟩)
  simpa [hz] using hs

end OMA.R_RiemannHypothesis_li_criterion_rhs_R1_H1_R1_H2_R3
