import OMAReductions.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1_H3_R1_H2_R2
import Mathlib

-- Credit: @YenidoganKursat
/-!
# From one circular mean to a local majorant

This is an alternative reduction of the interior domination step in the
boundary argument of @Eloitor (PR #263520). For each spacetime point,
apply the Cauchy formula on a circle lying strictly inside the upper
half-plane. A factor of two controls all shifts in the half-radius disk
simultaneously. The remaining spacetime estimate is the integrability
of a single circular mean, restricted to the unit ball.

No reflection positivity or joint continuity of the continued kernel
is assumed here.
-/

namespace OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1_H3_R1_H2_R2_H2_R2

open OMA.S_wpc_yang_mills_existence_and_mass_gap
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open MeasureTheory Metric Real

open OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1_H3_R1_H2_R2

/-- A scalar Cauchy estimate uniform in the evaluation point. -/
def H1 : Prop :=
  ∀ (z : ℂ) (r : ℝ), 0 < r → ∀ f : ℂ → ℂ,
    DifferentiableOn ℂ f (closedBall z r) →
    ∀ w ∈ ball z (r / 2), ‖f w‖ ≤ 2 * circleAverage (fun u => ‖f u‖) z r

/-- One surrounding circle per center with integrable average in spacetime. -/
def H2 : Prop :=
  ∀ (g : GaugeGroup) (C : WilsonFamily g) (order : ℕ → ℕ) (T : Hierarchy C),
    1 ≤ g.n → g.IsSimple → WilsonRegularity C → StrictMono order →
    T.Properties order → HasCurvatureFieldContent T → HasTranslationStressTensor T →
    let h : Fin 2 → ℝ := ![-1, 1]
    let K := fun (z : ℂ) (x : Points 2) =>
      T.continuation (fun _ : Fin 2 => ⟨4,T.centeredTrace⟩)
        (fun i => (time (x i) : ℂ) + z * h i) (Hierarchy.spatialPoints x)
    ∀ z : ℂ, 0 < z.im → ∃ r : ℝ, 0 < r ∧ closedBall z r ⊆ {w | 0 < w.im} ∧
      Integrable ((ball (0 : Points 2) 1).indicator
        (fun x => circleAverage (fun u => ‖K u x‖) z r))

set_option maxHeartbeats 1200000 in
theorem main : H1 → H2 → OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1_H3_R1_H2_R2.H2 := by
  intro disk avg g C order T hn hs hw ho hp hf ht h K z hz
  have inc : StrictMono (![-1, 1] : Fin 2 → ℝ) := by
    rw [Fin.strictMono_iff_lt_succ]
    intro i
    fin_cases i
    norm_num
  obtain ⟨r, hr, sub, hi⟩ := avg g C order T hn hs hw ho hp hf ht z hz
  refine ⟨r / 2, half_pos hr, _, hi.const_mul 2, ?_⟩
  apply Filter.Eventually.of_forall
  intro x hx w hw'
  have hx' : x ∈ ball (0 : Points 2) 1 := by simpa using hx
  rw [Set.indicator_of_mem hx']
  exact disk z r hr (fun u => K u x)
    ((line_analytic hp.reconstruction _ h inc x).mono sub) w hw'

end OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1_H3_R1_H2_R2_H2_R2
