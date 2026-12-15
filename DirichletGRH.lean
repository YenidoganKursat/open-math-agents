import New.Reduction.OneSidedBound

/-!
# Dirichlet GRH through upper half-strip character products

The conclusion below is exactly the strip assertion for every modulus and every
Dirichlet character. A zero away from the line would produce a zero in the
upper right half-strip at all sufficiently divisible levels. Each fixed compact
window needs only one product over characters, at a multiple of m!. The transfer
and the compactness argument use Mathlib.
The arithmetic inputs are the one-sided prime remainder estimate and its
nonvanishing criterion in Levent Alpöge's proof with Claude. The choice of
residue follows the argument in New/Reduction/OneSidedBound.lean.

Upstream project (Apache-2.0), Lean v4.35.0:
https://github.com/leanprover-community/riemann-hypothesis/tree/1053c8dddfb0a168e8a60ac437d06f665fd012df/grh
Run `lake env lean DirichletGRH.lean` in that built project.

This is a derived proof of a previously formalized statement. It carries no
claim of priority or of independence from the cited arithmetic results.
-/

-- SPDX-License-Identifier: Apache-2.0
-- Upstream GRH development copyright 2026 Anthropic, PBC.
-- Registry sources copyright 2026 Guillaume Baud and the Left to Solve contributors.
-- Conjugation argument adapted and generalized from the Oceanswave solution.
-- https://github.com/lefttosolve2/open-math-agents/blob/5383efd711c6d00ef33aeb53ab0fa2f1b57a70ac/proofs/ERH.extended_riemann_hypothesis.R2.H2.R2.H2.R1.H1.lean
namespace DirichletWindows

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

/-- Every off-line strip zero yields one point in the upper right half-strip
which is a zero at every multiple of the original level. -/
def H1 : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ),
    0 < s.re → s.re < 1 → χ.LFunction s = 0 → s.re ≠ 1 / 2 →
    ∃ w : ℂ, 1 / 2 < w.re ∧ w.re < 1 ∧ 0 ≤ w.im ∧
      ∀ (N : ℕ) [NeZero N], q ∣ N → ∃ ψ : DirichletCharacter ℂ N, ψ.LFunction w = 0

/-- A single level divisible by m! must work on the entire m-th compact window.
The positive lower bound may depend on m, but not on the point or the character. -/
def H2 : Prop :=
  ∀ m : ℕ, ∃ (N : ℕ) (_ : NeZero N), m.factorial ∣ N ∧
    ∃ c : ℝ, 0 < c ∧ ∀ s : ℂ, ‖s‖ ≤ (m : ℝ) →
      1 / ((m : ℝ) + 4) ≤ s.re - 1 / 2 → 1 / ((m : ℝ) + 4) ≤ 1 - s.re →
      0 ≤ s.im →
      c ≤ ‖∏ ψ : DirichletCharacter ℂ N, ψ.LFunction s‖

/-- Removing the Euler corrections cannot remove a zero in the open strip. -/
lemma primitive_zero {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    [NeZero χ.conductor] {s : ℂ} (h₀ : 0 < s.re) (h₁ : s.re < 1)
    (hz : χ.LFunction s = 0) : χ.primitiveCharacter.LFunction s = 0 := by
  have hs : s ≠ 1 := by rintro rfl; simp at h₁
  have he := LFunction_changeLevel χ.conductor_dvd_level χ.primitiveCharacter
    (s := s) (.inr hs)
  rw [changeLevel_primitiveCharacter, hz] at he
  apply (mul_eq_zero.mp he.symm).resolve_right
  apply Finset.prod_ne_zero_iff.mpr
  intro p hp
  have hprime := Nat.prime_of_mem_primeFactors hp
  have hpow : ‖(p : ℂ) ^ (-s)‖ < 1 := by
    rw [Complex.norm_natCast_cpow_of_pos hprime.pos]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hprime.one_lt)
      (by simpa using h₀)
  have hlt : ‖χ.primitiveCharacter p * (p : ℂ) ^ (-s)‖ < 1 := by
    rw [norm_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _)
      (χ.primitiveCharacter.norm_le_one _)) hpow
  intro h
  rw [← sub_eq_zero.mp h, norm_one] at hlt
  exact lt_irrefl _ hlt

/-- The reflected zero belongs to the inverse primitive character. -/
lemma reflect_zero {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) {s : ℂ} (h₀ : 0 < s.re) (h₁ : s.re < 1)
    (hz : χ.LFunction s = 0) : (χ⁻¹).LFunction (1 - s) = 0 := by
  have hs : s ≠ 0 := by rintro rfl; simp at h₀
  have hw : 1 - s ≠ 0 := sub_ne_zero.mpr (by rintro rfl; simp at h₁)
  have hγ : χ.gammaFactor s ≠ 0 := by
    rcases χ.even_or_odd with h | h
    · rw [h.gammaFactor_def]
      exact Complex.Gammaℝ_ne_zero_of_re_pos h₀
    · rw [h.gammaFactor_def]
      exact Complex.Gammaℝ_ne_zero_of_re_pos (by simp only [Complex.add_re, Complex.one_re]; linarith)
  rw [LFunction_eq_completed_div_gammaFactor χ s (.inl hs)] at hz
  have hc : χ.completedLFunction s = 0 := (div_eq_zero_iff.mp hz).resolve_right hγ
  have hi : (χ⁻¹).IsPrimitive := by
    rw [isPrimitive_def, conductor_inv]
    exact hχ
  rw [LFunction_eq_completed_div_gammaFactor _ _ (.inl hw),
    hi.completedLFunction_one_sub, inv_inv, hc, mul_zero, zero_div]

lemma lift_zero {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {s : ℂ}
    (h₁ : s.re < 1) (hz : χ.LFunction s = 0) (N : ℕ) [NeZero N] (h : q ∣ N) :
    ∃ ψ : DirichletCharacter ℂ N, ψ.LFunction s = 0 := by
  have hs : s ≠ 1 := by rintro rfl; simp at h₁
  refine ⟨changeLevel h χ, ?_⟩
  rw [LFunction_changeLevel h χ (.inr hs), hz, zero_mul]

/-- After complex conjugation the same witness works in the upper half-strip.
The level is allowed to be a divisor of the original modulus. -/
lemma upper_zero {d q : ℕ} [NeZero d] (h : d ∣ q)
    (χ : DirichletCharacter ℂ d) {s : ℂ} (hl : 1 / 2 < s.re) (hr : s.re < 1)
    (hz : χ.LFunction s = 0) :
    ∃ w : ℂ, 1 / 2 < w.re ∧ w.re < 1 ∧ 0 ≤ w.im ∧
      ∀ (N : ℕ) [NeZero N], q ∣ N → ∃ ψ : DirichletCharacter ℂ N, ψ.LFunction w = 0 := by
  rcases le_or_gt 0 s.im with hu | hu
  · exact ⟨s, hl, hr, hu, fun N _ hn => lift_zero χ hr hz N (h.trans hn)⟩
  · have hp : conj s ≠ 1 := by
      intro e
      have := congrArg Complex.re e
      simp at this
      exact hr.ne this
    have hc : (χ⁻¹).LFunction (conj s) = 0 := by
      rw [conjugate_character χ _ hp, Complex.conj_conj, hz, map_zero]
    exact ⟨conj s, hl, hr, by simpa using hu.le,
      fun N _ hn => lift_zero (s := conj s) χ⁻¹ hr hc N (h.trans hn)⟩

theorem transport : H1 := by
  intro q _ χ s h₀ h₁ hz hoff
  rcases lt_or_gt_of_ne hoff with hl | hr
  · let inst : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
    have hp := primitive_zero χ h₀ h₁ hz
    have hw := reflect_zero χ.primitiveCharacter_isPrimitive h₀ h₁ hp
    refine upper_zero χ.conductor_dvd_level _ ?_ ?_ hw
    · simp only [Complex.sub_re, Complex.one_re]; linarith
    · simp only [Complex.sub_re, Complex.one_re]; linarith
  · exact upper_zero (dvd_refl q) χ hr h₁ hz

/-- A zero persists across levels, so just one product per window suffices. -/
theorem all_characters : H1 → H2 →
    ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ),
    0 < s.re → s.re < 1 → χ.LFunction s = 0 → s.re = 1 / 2 := by
  intro ht hb q _ χ s h₀ h₁ hz
  by_contra hoff
  obtain ⟨w, hw, hw', hu, lift⟩ := ht q χ s h₀ h₁ hz hoff
  have ha := sub_pos.mpr hw
  have hd := sub_pos.mpr hw'
  obtain ⟨m, hm⟩ := exists_nat_gt
    (max (max (q : ℝ) ‖w‖) (max (1 / (w.re - 1 / 2)) (1 / (1 - w.re))))
  rw [max_lt_iff, max_lt_iff, max_lt_iff] at hm
  have hqm : q ≤ m := by exact_mod_cast hm.1.1.le
  have inside (x : ℝ) (hx : 0 < x) (hx' : 1 / x < (m : ℝ)) :
      1 / ((m : ℝ) + 4) ≤ x := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < m + 4)]
    nlinarith [(div_lt_iff₀ hx).mp hx']
  obtain ⟨N, hN, dvd, c, hc, bound⟩ := hb m
  obtain ⟨ψ, hψ⟩ := lift N ((Nat.dvd_factorial (NeZero.pos q) hqm).trans dvd)
  have h := bound w hm.1.2.le (inside _ ha hm.2.1) (inside _ hd hm.2.2) hu
  have zero : (∏ ξ : DirichletCharacter ℂ N, ξ.LFunction w) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ ψ) hψ
  rw [zero, norm_zero] at h
  exact hc.not_ge h

/-- Compactness converts the pointwise estimate into a uniform positive bound for
the entire finite character product, including the empty-window case. -/
theorem windows_of_nonzero
    (nz : ∀ (m : ℕ) [NeZero (18480 * m.factorial)]
      (χ : DirichletCharacter ℂ (18480 * m.factorial)) (s : ℂ),
      1 / ((m : ℝ) + 4) ≤ s.re - 1 / 2 → 1 / ((m : ℝ) + 4) ≤ 1 - s.re →
      0 ≤ s.im → χ.LFunction s ≠ 0) : H2 := by
  intro m
  let N : ℕ := 18480 * m.factorial
  let inst : NeZero N := ⟨Nat.mul_ne_zero (by decide) (Nat.factorial_ne_zero m)⟩
  let K := Metric.closedBall (0 : ℂ) (m : ℝ) ∩
    {s : ℂ | 1 / ((m : ℝ) + 4) ≤ s.re - 1 / 2 ∧ 1 / ((m : ℝ) + 4) ≤ 1 - s.re ∧
      0 ≤ s.im}
  have hK : IsCompact K := by
    apply (isCompact_closedBall (0 : ℂ) (m : ℝ)).inter_right
    exact (isClosed_le continuous_const (Complex.continuous_re.sub continuous_const)).inter
      ((isClosed_le continuous_const (continuous_const.sub Complex.continuous_re)).inter
        (isClosed_le continuous_const Complex.continuous_im))
  let f := fun s : ℂ => ∏ χ : DirichletCharacter ℂ N, χ.LFunction s
  have hcont : ContinuousOn f K := by
    apply continuousOn_finsetProd (f := fun χ : DirichletCharacter ℂ N => χ.LFunction)
    intro χ _ s hs
    have hp : s ≠ 1 := by
      rintro rfl
      have h := hs.2.2.1
      rw [Complex.one_re, sub_self] at h
      exact (by positivity : (0 : ℝ) < 1 / ((m : ℝ) + 4)).not_ge h
    exact (χ.differentiableAt_LFunction s (.inl hp)).continuousAt.continuousWithinAt
  have hpos : ∀ s ∈ K, 0 < ‖f s‖ := by
    intro s hs
    refine norm_pos_iff.mpr (Finset.prod_ne_zero_iff.mpr ?_)
    intro χ _
    exact nz m χ s hs.2.1 hs.2.2.1 hs.2.2.2
  obtain ⟨c, hc, hbound⟩ := hK.exists_forall_le' hcont.norm hpos
  refine ⟨N, inferInstance, dvd_mul_left m.factorial 18480, c, hc, ?_⟩
  intro s hs hl hr hu
  exact hbound s ⟨Metric.mem_closedBall.mpr (by simpa using hs), hl, hr, hu⟩

/-- At the level Q = 18480 m! the residue Q/2 - 1 is a unit congruent to 7 modulo 8.
Apply the one-sided estimate at a *single* exponent across the whole window. -/
lemma window_nonzero (m : ℕ) [NeZero (18480 * m.factorial)]
    (χ : DirichletCharacter ℂ (18480 * m.factorial)) {s : ℂ}
    (hl : 1 / ((m : ℝ) + 4) ≤ s.re - 1 / 2)
    (hr : 1 / ((m : ℝ) + 4) ≤ 1 - s.re) : χ.LFunction s ≠ 0 := by
  have hf := Nat.factorial_pos m
  let a : ℕ := 9240 * m.factorial - 1
  have ha : 18480 * m.factorial = 2 * (a + 1) := by unfold a; omega
  have ha8 : a % 8 = 7 := by unfold a; omega
  have hac : a.Coprime (18480 * m.factorial) := by
    rw [ha]
    exact (Nat.odd_iff.mpr (by omega : a % 2 = 1)).coprime_two_right.mul_right (by simp)
  let ε : ℝ := (1 / ((m : ℝ) + 4)) / 2
  have he : 0 < ε := by unfold ε; positivity
  have hs : s ≠ 1 := by
    intro h
    rw [h, Complex.one_re] at hr
    unfold ε at he
    linarith
  refine New.LFunction_ne_zero_of_primeRemainder_le (d₀ := a) (β := 1 / 2 + ε)
    (by omega) ha8 hac (lt_add_of_pos_right _ he) ?_ χ hs ?_
  · intro d hd
    rw [show a = 18480 * m.factorial / 2 - 1 by omega] at hd
    rw [show (1 : ℝ) / 2 + ε - 1 = -1 / 2 + ε by ring]
    exact New.eventually_primeRemainder_le_rpow (dvd_mul_right 18480 m.factorial) hd he
  · unfold ε at *
    linarith

theorem windows : H2 :=
  windows_of_nonzero fun m _ χ _ hl hr _ => window_nonzero m χ hl hr

/-- Generalized Riemann Hypothesis for Dirichlet L-functions. -/
theorem dirichletGRH :
    ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
      0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2 :=
  all_characters transport windows

/-- The restriction to primitive characters, at the existing registry signature. -/
theorem primitiveDirichletGRH : PrimitiveDirichletLZerosOnLine := by
  intro q _ χ _
  exact dirichletGRH q χ

end DirichletWindows

example : DirichletLZerosOnLine := DirichletWindows.dirichletGRH

#print axioms DirichletWindows.conjugate_character
#print axioms DirichletWindows.transport
#print axioms DirichletWindows.all_characters
#print axioms DirichletWindows.windows
#print axioms DirichletWindows.dirichletGRH
#print axioms DirichletWindows.primitiveDirichletGRH

