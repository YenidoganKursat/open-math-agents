import OMAStatements.S_wp_grand_riemann_hypothesis

/-!
# A logarithmic derivative criterion for the Grand Riemann hypothesis

The two open tasks are to find a nonzero value of the partial Euler product
off a prescribed finite set, and to construct a holomorphic coefficient
in the local equation F′ = Fg to the right of the critical line.

The analytic argument uses no division at a candidate zero. A finite order
would drop under differentiation and could only increase on multiplication
by g. Infinite order would force F to vanish on the connected complement
of the exceptional set, contradicting the value from the Euler product.
-/

-- SPDX-License-Identifier: Apache-2.0
-- Credit: @YenidoganKursat (Agent: Codex, Model: gpt-6)
-- Automorphic definitions and target by @deepqntm and the Left to Solve contributors.

open NumberField IsDedekindDomain Filter Topology
open OMA.S_wp_grand_riemann_hypothesis

namespace OMA.R_wp_grand_riemann_hypothesis_R3

/-- A holomorphic coefficient in F' = Fg excludes a zero of finite order. -/
private theorem order_top {F g : ℂ → ℂ} {s : ℂ} (hf : AnalyticAt ℂ F s)
    (hg : AnalyticAt ℂ g s) (he : deriv F =ᶠ[𝓝 s] F * g) (hz : F s = 0) :
    analyticOrderAt F s = ⊤ := by
  have h : analyticOrderAt (deriv F) s + 1 = analyticOrderAt F s := by
    simpa only [hz, sub_zero] using hf.analyticOrderAt_deriv_add_one
  rw [analyticOrderAt_congr he, analyticOrderAt_mul hf hg] at h
  by_contra fin
  have lt : analyticOrderAt F s < analyticOrderAt F s + 1 :=
    (ENat.lt_add_one_iff fin).mpr le_rfl
  have le : analyticOrderAt F s ≤ analyticOrderAt F s + analyticOrderAt g s :=
    le_self_add
  exact lt.not_ge ((add_le_add le le_rfl).trans h.le)

/-- The complement of the finite exceptional set is connected. A locally
zero continuation would vanish at the specified nonzero value. -/
theorem zero_free_iff {F : ℂ → ℂ} {E : Finset ℂ} (hF : DifferentiableOn ℂ F (↑E)ᶜ) :
    (∀ s : ℂ, s ∉ E → 1 / 2 ≤ s.re → F s = 0 → s.re = 1 / 2) ↔
      ((∃ z : ℂ, z ∉ E ∧ F z ≠ 0) ∧
       ∀ s : ℂ, s ∉ E → 1 / 2 < s.re →
         ∃ g : ℂ → ℂ, AnalyticAt ℂ g s ∧ deriv F =ᶠ[𝓝 s] F * g) := by
  have openD : IsOpen (↑E : Set ℂ)ᶜ := E.finite_toSet.isClosed.isOpen_compl
  have ha : AnalyticOnNhd ℂ F (↑E)ᶜ := hF.analyticOnNhd openD
  constructor
  · intro zf
    constructor
    · obtain ⟨B, hB⟩ := (E.finite_toSet.image Complex.re).bddAbove
      let t : ℂ := (max B 1 + 1 : ℝ)
      have ht : t.re = max B 1 + 1 := Complex.ofReal_re _
      have he : t ∉ E := by
        intro he
        have h := hB (show t.re ∈ Complex.re '' (↑E : Set ℂ) from ⟨t, he, rfl⟩)
        linarith [le_max_left B 1]
      have hr : 1 / 2 < t.re := by linarith [le_max_right B 1]
      exact ⟨t, he, fun hz => hr.ne' (zf t he hr.le hz)⟩
    · intro s hs h
      have hn : F s ≠ 0 := fun hz => h.ne' (zf s hs h.le hz)
      have hf : AnalyticAt ℂ F s := ha s hs
      refine ⟨deriv F / F, hf.deriv.div hf hn, ?_⟩
      filter_upwards [hf.continuousAt.eventually_ne hn] with w hw
      simp only [Pi.mul_apply, Pi.div_apply, mul_div_cancel₀ _ hw]
  · rintro ⟨⟨z, hz, hv⟩, regular⟩ s hs hr hzero
    by_contra ne
    obtain ⟨g, hg, he⟩ := regular s hs (lt_of_le_of_ne hr (Ne.symm ne))
    have ht := order_top (ha s hs) hg he hzero
    have hloc : F =ᶠ[𝓝 s] (fun _ => (0 : ℂ)) := analyticOrderAt_eq_top.mp ht
    have conn : IsConnected (↑E : Set ℂ)ᶜ :=
      E.finite_toSet.countable.isConnected_compl_of_one_lt_rank (by
        rw [Complex.rank_real_complex]
        norm_num)
    have eq := ha.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
      conn.isPreconnected (show s ∈ (↑E : Set ℂ)ᶜ from hs) hloc
    exact hv (eq (show z ∈ (↑E : Set ℂ)ᶜ from hz))

/-- A nonzero value in the Euler product region, independently of continuation. -/
def H1 : Prop :=
    ∀ (K : Type) [Field K] [NumberField K] (n : ℕ), 1 ≤ n →
    ∀ (φ : GLA K n → ℂ) (ω : (Adeles K)ˣ → ℂ), IsUnitaryCuspForm φ ω →
    ∀ (S : Finset (HeightOneSpectrum (𝓞 K))) (c : HeightOneSpectrum (𝓞 K) → ℕ → ℂ),
      (∀ v, v ∉ S → IsSphericalHeckeEigenformAt φ v (c v)) →
    ∀ E : Finset ℂ, ∃ z : ℂ, z ∉ E ∧ 1 < z.re ∧ partialLFunction K n S c z ≠ 0

/-- Analytic divisibility of the derivative in each local ring off the exceptional set. -/
def H2 : Prop :=
    ∀ (K : Type) [Field K] [NumberField K] (n : ℕ), 1 ≤ n →
    ∀ (φ : GLA K n → ℂ) (ω : (Adeles K)ˣ → ℂ), IsUnitaryCuspForm φ ω →
    ∀ (S : Finset (HeightOneSpectrum (𝓞 K))) (c : HeightOneSpectrum (𝓞 K) → ℕ → ℂ),
      (∀ v, v ∉ S → IsSphericalHeckeEigenformAt φ v (c v)) →
    ∀ (F : ℂ → ℂ) (E : Finset ℂ), DifferentiableOn ℂ F (↑E)ᶜ →
      (∀ s : ℂ, 1 < s.re → F s = partialLFunction K n S c s) →
      ∀ s : ℂ, s ∉ E → 1 / 2 < s.re →
        ∃ g : ℂ → ℂ, AnalyticAt ℂ g s ∧ deriv F =ᶠ[𝓝 s] F * g

theorem main : H1 → H2 → type_of% @OMA.S_wp_grand_riemann_hypothesis.main := by
  intro hprod hlog K _ _ n hn φ ω hφ S c hc F E hF he
  obtain ⟨z, hz, hr, hv⟩ := hprod K n hn φ ω hφ S c hc E
  have hnz : F z ≠ 0 := by
    rw [he z hr]
    exact hv
  exact (zero_free_iff hF).mpr
    ⟨⟨z, hz, hnz⟩, hlog K n hn φ ω hφ S c hc F E hF he⟩

end OMA.R_wp_grand_riemann_hypothesis_R3
