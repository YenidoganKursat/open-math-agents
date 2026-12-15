import OMAReductions.R_ERH_extended_riemann_hypothesis_R2_H2_R2_H2_R1

-- Shorter proof. The original solution is by Oceanswave.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5383efd711c6d00ef33aeb53ab0fa2f1b57a70ac/proofs/ERH.extended_riemann_hypothesis.R2.H2.R2.H2.R1.H1.lean

open DirichletCharacter
open scoped ComplexConjugate Topology

/-- Conjugation of Dirichlet series extends across the punctured plane.
No assumption on the conductor is required. -/
lemma conjugate_character {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (s : ℂ) (hs : s ≠ 1) : (χ⁻¹).LFunction s = conj (χ.LFunction (conj s)) := by
  have hc := (isConnected_compl_singleton_of_one_lt_rank
    (by rw [Complex.rank_real_complex]; exact Cardinal.one_lt_two :
      (1 : Cardinal) < Module.rank ℝ ℂ) (1 : ℂ)).isPreconnected
  have hf : AnalyticOnNhd ℂ (χ⁻¹).LFunction ({1}ᶜ : Set ℂ) :=
    DifferentiableOn.analyticOnNhd (fun z hz =>
      ((χ⁻¹).differentiableAt_LFunction z (.inl hz)).differentiableWithinAt)
      isOpen_compl_singleton
  have hg : AnalyticOnNhd ℂ (conj ∘ χ.LFunction ∘ conj) ({1}ᶜ : Set ℂ) := by
    apply DifferentiableOn.analyticOnNhd _ isOpen_compl_singleton
    intro z hz
    refine (differentiableAt_conj_conj_iff.mpr
      (χ.differentiableAt_LFunction _ (.inl ?_))).differentiableWithinAt
    exact fun e => hz (by simpa using congrArg (starRingEnd ℂ) e)
  refine AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq hf hg hc
    (show (2 : ℂ) ∈ ({1}ᶜ : Set ℂ) by simp) ?_ hs
  filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
    (by norm_num : (1 : ℝ) < (2 : ℂ).re)] with z hz
  change 1 < z.re at hz
  simp only [Function.comp_apply, LFunction_eq_LSeries _ hz,
    LFunction_eq_LSeries χ (show 1 < (conj z).re from hz), LSeries, Complex.conj_tsum]
  refine tsum_congr fun n => ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn, map_div₀,
      ← Complex.conj_cpow _ _ (by rw [Complex.natCast_arg]; exact Real.pi_ne_zero.symm),
      map_natCast (starRingEnd ℂ) n]
    exact congrArg (fun a : ℂ => a / (n : ℂ) ^ z) (MulChar.star_apply' χ (n : ZMod q)).symm

theorem OMA.solution : OMA.R_ERH_extended_riemann_hypothesis_R2_H2_R2_H2_R1.H1 := by
  constructor
  · intro χ hχ
    have h : χ = 1 := by
      apply MulChar.ext
      intro u
      rw [Subsingleton.elim u 1]
      simp
    rw [isPrimitive_def, h, conductor_one] at hχ
    omega
  · intro q _ χ hχ
    refine ⟨?_, conjugate_character χ⟩
    rw [isPrimitive_def, conductor_inv]
    exact hχ
