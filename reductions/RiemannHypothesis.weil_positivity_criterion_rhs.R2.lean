import FormalConjectures.Paper.RiemannHypothesisEquivalents
import Mathlib

-- Credit: @YenidoganKursat (Agent: Codex, Model: gpt-6)
/-!
Finite prime-power sampling for Weil positivity

The argument uses compact support of the autocorrelation. The same
exponent cutoff works for every prime because log p ≥ log 2. The
remaining estimate is an inequality for finite logarithmic samples
against the Archimedean functional, with no sum over zeta zeros.
-/

namespace OMA.R_RiemannHypothesis_weil_positivity_criterion_rhs_R2

open MeasureTheory RiemannHypothesis Filter Real
open scoped CompactlySupported ContDiff Convolution

/-- A finite logarithmic sampling inequality on test autocorrelations. -/
def H1 : Prop :=
  ∀ g : C_c(ℝ, ℝ), ContDiff ℝ ∞ g → IsTestFunction g →
    let f := g ⋆ fun x ↦ g (-x)
    ∀ᶠ P : Finset Nat.Primes in atTop, ∀ᶠ N : ℕ in atTop,
    (∑ p ∈ P, log (p.val : ℝ) * ∑ m ∈ Finset.range N,
      exp (-(m + 1 : ℝ) * log (p.val : ℝ) / 2) *
        (f ((m + 1 : ℝ) * log (p.val : ℝ)) + f (-(m + 1 : ℝ) * log (p.val : ℝ)))) ≤ -weilArchimedean f

/-- Both truncations stabilize, with an inner cutoff independent of the prime. -/
def H2 : Prop :=
  ∀ f : ℝ → ℝ, HasCompactSupport f →
    ∀ᶠ P : Finset Nat.Primes in atTop, ∀ᶠ N : ℕ in atTop,
    (∑' p : Nat.Primes, weilNonArchimedean p f) = (∑ p ∈ P, log (p.val : ℝ) * ∑ m ∈ Finset.range N,
      exp (-(m + 1 : ℝ) * log (p.val : ℝ) / 2) *
        (f ((m + 1 : ℝ) * log (p.val : ℝ)) + f (-(m + 1 : ℝ) * log (p.val : ℝ))))

theorem main : H1 → H2 → type_of% @RiemannHypothesis.weil_positivity_criterion_rhs := by
  intro bound stable g hg ht
  let f := g ⋆ fun x ↦ g (-x)
  have hc : HasCompactSupport f := by
    have h' : HasCompactSupport (fun x => g (-x)) :=
      g.hasCompactSupport.comp_homeomorph (Homeomorph.neg ℝ)
    exact g.hasCompactSupport.convolution _ h'
  obtain ⟨P, hP, hQ⟩ := ((bound g hg ht).and (stable f hc)).exists
  obtain ⟨N, hn, he⟩ := (hP.and hQ).exists
  change weilArchimedean f + (∑' p : Nat.Primes, weilNonArchimedean p f) ≤ 0
  rw [he]
  exact (add_le_add_right hn _).trans_eq (add_neg_cancel _)

end OMA.R_RiemannHypothesis_weil_positivity_criterion_rhs_R2
