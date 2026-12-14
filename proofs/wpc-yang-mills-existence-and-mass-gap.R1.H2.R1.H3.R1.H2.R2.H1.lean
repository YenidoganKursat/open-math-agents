import OMAReductions.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1_H3_R1_H2_R2
import Mathlib

-- SPDX-License-Identifier: Apache-2.0
-- Copyright 2026 Guillaume Baud and the Left to Solve contributors.
-- Adapted from @rautej1, https://github.com/lefttosolve2/open-math-agents/pull/273519
-- Source revision e52f88e9b0e473ade0163f071a8e3d9591fee3de.
-- The one-disk Taylor lemma and imaginary-time restriction are adapted
-- from the above source. Credit for the two-coordinate proof: @YenidoganKursat.
/-!
Two disks for the two-time slice. Use the first time and the difference
of the two times as independent complex coordinates. A disk tangent to
the boundary reaches the required gap. The common translation is entire.
This gives joint measurability without a chain of overlapping disks.
-/
open Filter Set Metric Complex Topology MeasureTheory
open scoped Classical

namespace SlicePropagation

variable {X : Type*} [MeasurableSpace X]

/- A pointwise limit only needs measurable approximants eventually. -/
lemma measurable_of_eventual {ι : Type*} (l : Filter ι) [l.NeBot] [l.IsCountablyGenerated]
    {F : ι → X → ℂ} {f : X → ℂ} (hm : ∀ᶠ i in l, Measurable (F i))
    (lim : ∀ x, Tendsto (fun i => F i x) l (𝓝 (f x))) : Measurable f := by
  obtain ⟨u, hu, h⟩ := exists_seq_forall_of_frequently hm.frequently
  exact measurable_of_tendsto_metrizable (f := F ∘ u) h ((tendsto_pi_nhds.mpr lim).comp hu)

/- The derivative can be taken entirely along the real axis. -/
lemma measurable_derivative (F : X → ℂ → ℂ) (z : ℂ)
    (hd : ∀ x, DifferentiableAt ℂ (F x) z)
    (hm : ∀ᶠ t : ℝ in 𝓝 0, Measurable fun x => F x (z + t)) :
    Measurable fun x => deriv (F x) z := by
  have here : Measurable fun x => F x z := by simpa using hm.self_of_nhds
  have realLim : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa using (continuous_ofReal.tendsto 0).mono_left (nhdsWithin_le_nhds
        (s := ({0} : Set ℝ)ᶜ))
    · filter_upwards [self_mem_nhdsWithin] with t ht
      simpa using ht
  refine measurable_of_eventual (𝓝[≠] (0 : ℝ))
    (F := fun t x => (t : ℂ)⁻¹ • (F x (z + t) - F x z)) ?_ ?_
  · filter_upwards [hm.filter_mono nhdsWithin_le_nhds] with t ht
    exact (ht.sub here).const_smul (t : ℂ)⁻¹
  · intro x
    exact (hasDerivAt_iff_tendsto_slope_zero.mp (hd x).hasDerivAt).comp realLim

/- Repeating real differentiation recovers the whole Taylor jet. -/
lemma measurable_jet (F : X → ℂ → ℂ) (c : ℂ) {r : ℝ} (hr : 0 < r)
    (hol : ∀ x, DifferentiableOn ℂ (F x) (ball c r))
    (hm : ∀ᶠ t : ℝ in 𝓝 0, Measurable fun x => F x (c + t)) (n : ℕ) :
    Measurable fun x => iteratedDeriv n (F x) c := by
  have analy (x : X) (z : ℂ) (hz : z ∈ ball c r) (k : ℕ) :
      AnalyticAt ℂ (iteratedDeriv k (F x)) z := by
    induction k with
    | zero => rw [iteratedDeriv_zero]; exact (hol x).analyticAt (isOpen_ball.mem_nhds hz)
    | succ k ih => rw [iteratedDeriv_succ]; exact ih.deriv
  suffices ∀ᶠ t : ℝ in 𝓝 0, Measurable fun x => iteratedDeriv n (F x) (c + t) by
    simpa using this.self_of_nhds
  induction n with
  | zero => simpa only [iteratedDeriv_zero] using hm
  | succ k ih =>
    have near : ∀ᶠ t : ℝ in 𝓝 0, c + (t : ℂ) ∈ ball c r := by
      have lim : Tendsto (fun t : ℝ => c + (t : ℂ)) (𝓝 0) (𝓝 c) := by
        simpa [Pi.add_def] using (continuous_const.add continuous_ofReal :
          Continuous (fun t : ℝ => c + (t : ℂ))).tendsto 0
      exact lim (ball_mem_nhds c hr)
    filter_upwards [near,ih.eventually_nhds] with t ht H
    simp only [iteratedDeriv_succ]
    apply measurable_derivative (fun x => iteratedDeriv k (F x)) _
      (fun x => (analy x _ ht k).differentiableAt)
    have lim : Tendsto (fun u : ℝ => t + u) (𝓝 0) (𝓝 t) := by
      simpa [Pi.add_def] using ((continuous_const.add continuous_id : Continuous (fun u : ℝ => t + u))).tendsto 0
    filter_upwards [lim H] with u hu
    simpa only [mem_preimage,mem_ofPred_eq,ofReal_add, add_assoc] using hu

lemma on_ball (F : X → ℂ → ℂ) (c : ℂ) {r : ℝ} (hr : 0 < r)
    (hol : ∀ x, DifferentiableOn ℂ (F x) (ball c r))
    (hm : ∀ᶠ t : ℝ in 𝓝 0, Measurable fun x => F x (c + t))
    {z : ℂ} (hz : z ∈ ball c r) : Measurable fun x => F x z := by
  have eq (x : X) := (Complex.hasSum_taylorSeries_on_ball (hol x) hz).tsum_eq
  simp_rw [← eq]
  exact Measurable.tsum fun k => ((measurable_jet F c hr hol hm k).const_smul
    ((z - c)^k)).const_smul (k.factorial : ℂ)⁻¹

end SlicePropagation

open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills

namespace ImaginaryRoot

variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C} {n : ℕ}

lemma initial (hr : T.Reconstructed) (v : Fin n → T.Tag) (u : Fin n → ℝ)
    (hu : StrictMono u) : Continuous fun x : Fin n → Space =>
      T.continuation v (fun i => (u i : ℂ) * I) x := by
  let R (x : Fin n → Space) : Points n :=
    WithLp.toLp 2 fun i => WithLp.toLp 2
      (Fin.snoc (α := fun _ : Fin 4 => ℝ) (fun j => (x i) j) (u i))
  have ct : Continuous R := by
    apply (PiLp.continuous_toLp _ _).comp
    apply continuous_pi
    intro i
    apply (PiLp.continuous_toLp _ _).comp
    apply continuous_pi
    intro j
    fin_cases j <;> simp [Fin.snoc] <;> fun_prop
  have ht (x : Fin n → Space) (i : Fin n) : time (R x i) = u i := by
    exact Fin.snoc_last (α := fun _ : Fin 4 => ℝ) (u i) (fun j => (x i) j)
  have sp (x) : Hierarchy.spatialPoints (R x) = x := by
    funext i
    ext j
    simp [Hierarchy.spatialPoints, R, spatial]
  have tm (x) : StrictMono fun i => time (R x i) := by simpa only [ht] using hu
  have sep (x) : R x ∈ WilsonFamily.separated n := by
    intro i j h
    exact (tm x).injective (congrArg time h)
  have eq (x) : T.continuation v (fun i => (u i : ℂ) * I) x =
      T.correlation (some T.selected) v (R x) := by
    rw [← hr.root v (R x) (tm x), sp]
    have eq : Hierarchy.imaginaryTimes (R x) = fun i => (u i : ℂ) * I := by
      funext i
      exact congrArg (fun r : ℝ => (r : ℂ) * I) (ht x i)
    rw [eq]
  simp_rw [eq]
  exact (hr.smooth _ _).continuousOn.comp_continuous ct sep

/-- A point of the right half-plane fits inside one disk centered on the
positive ray and tangent to the imaginary axis. -/
private lemma enclosing_disk (z : ℂ) (hz : 0 < z.re) :
    ∃ R : ℝ, 0 < R ∧ z ∈ ball (R : ℂ) R ∧ ∀ w ∈ ball (R : ℂ) R, 0 < w.re := by
  obtain ⟨R,hR⟩ := exists_gt (max (0 : ℝ) (normSq z / (2 * z.re)))
  have pos := (le_max_left _ _).trans_lt hR
  have aux := (div_lt_iff₀ (by positivity : 0 < 2 * z.re)).mp
    ((le_max_right _ _).trans_lt hR)
  refine ⟨R,pos,?_,?_⟩
  · rw [mem_ball, dist_eq_norm]
    have hsq : ‖z - (R : ℂ)‖ ^ 2 < R ^ 2 := by
      rw [← normSq_eq_norm_sq, normSq_apply]
      rw [normSq_apply] at aux
      simp only [sub_re, sub_im, ofReal_re, ofReal_im, sub_zero]
      nlinarith
    nlinarith
  · intro w hw
    rw [mem_ball, dist_eq_norm] at hw
    have lower := (abs_lt.mp ((abs_re_le_norm _).trans_lt hw)).1
    rw [sub_re, ofReal_re] at lower
    linarith

private lemma ordered_pair (a d : ℂ) (hd : 0 < d.im) :
    ![a,a+d] ∈ Hierarchy.orderedTube 2 := by
  change StrictMono (fun i => (![a,a+d] i).im)
  rw [Fin.strictMono_iff_lt_succ]
  intro i
  fin_cases i
  simpa using hd

/-- First continue the gap, while keeping the first time imaginary. -/
private lemma gap_slice (hr : T.Reconstructed) (v : Fin 2 → T.Tag)
    (a : ℝ) (d : ℂ) (hd : 0 < d.im) :
    Measurable fun x : Fin 2 → Space => T.continuation v ![a * I, a * I + d] x := by
  let W (z : ℂ) : Fin 2 → ℂ := ![a * I, a * I + z * I]
  let F (x : Fin 2 → Space) (z : ℂ) := T.continuation v (W z) x
  obtain ⟨R,hR,hz,hpos⟩ := enclosing_disk (d * (-I)) (by simpa using hd)
  have diff : Differentiable ℂ W := by
    apply differentiable_pi.mpr
    intro i
    fin_cases i <;> simp [W]
  have hol (x) : DifferentiableOn ℂ (F x) (ball (R : ℂ) R) := by
    apply (hr.analytic v x).comp diff.differentiableOn
    intro w hw
    exact ordered_pair _ (w*I) (by simpa using hpos w hw)
  have hm : ∀ᶠ t : ℝ in 𝓝 0, Measurable fun x => F x ((R : ℂ) + t) := by
    filter_upwards [lt_mem_nhds (neg_lt_zero.mpr hR)] with t ht
    let u : Fin 2 → ℝ := ![a, a+(R+t)]
    have mon : StrictMono u := by
      rw [Fin.strictMono_iff_lt_succ]
      intro i
      fin_cases i
      simp [u]
      linarith
    have eq : W ((R : ℂ)+t) = (fun i => (u i : ℂ) * I) := by
      funext i
      fin_cases i <;> simp [W,u,add_mul]
    simp only [F, eq]
    exact (initial hr v u mon).measurable
  have result := SlicePropagation.on_ball F (R : ℂ) hR hol hm hz
  simpa [F,W,mul_assoc] using result

/-- The common time translation is entire, so a second disk suffices. -/
private lemma translated (hr : T.Reconstructed) (v : Fin 2 → T.Tag)
    (a d : ℂ) (hd : 0 < d.im) :
    Measurable fun x : Fin 2 → Space => T.continuation v ![a,a+d] x := by
  let W (w : ℂ) : Fin 2 → ℂ := ![w * I, w * I + d]
  let F (x : Fin 2 → Space) (w : ℂ) := T.continuation v (W w) x
  let R := ‖a * (-I)‖ + 1
  have pos : 0 < R := by unfold R; positivity
  have diff : Differentiable ℂ W := by
    apply differentiable_pi.mpr
    intro i
    fin_cases i <;> simp [W]
  have hol (x) : DifferentiableOn ℂ (F x) (ball 0 R) :=
    (hr.analytic v x).comp diff.differentiableOn fun _ _ => ordered_pair _ d hd
  have hm : ∀ᶠ t : ℝ in 𝓝 0, Measurable fun x => F x (0+t) := by
    filter_upwards with t
    rw [zero_add]
    exact gap_slice hr v t d hd
  have hz : a * (-I) ∈ ball (0 : ℂ) R := by rw [mem_ball, dist_zero_right]; exact lt_add_one _
  have result := SlicePropagation.on_ball F 0 pos hol hm hz
  simpa [F,W,mul_assoc] using result

theorem continuation_joint (hr : T.Reconstructed) (v : Fin 2 → T.Tag) :
    Measurable (fun p : ↥(Hierarchy.orderedTube 2) × (Fin 2 → Space) =>
      T.continuation v p.1 p.2) := by
  apply measurable_uncurry_of_continuous_of_measurable
    (u := fun z : ↥(Hierarchy.orderedTube 2) => T.continuation v z)
  · intro x
    exact (hr.analytic v x).continuousOn.comp_continuous continuous_subtype_val (fun z => z.property)
  intro z
  have hd : 0 < (z.val 1 - z.val 0).im := by
    rw [sub_im, sub_pos]
    exact (show StrictMono fun i => (z.val i).im from z.property) (by decide : (0 : Fin 2) < 1)
  have e : ![z.val 0, z.val 0 + (z.val 1 - z.val 0)] = z.val := by
    funext i
    fin_cases i <;> simp
  simpa only [e] using translated hr v (z.val 0) (z.val 1 - z.val 0) hd

theorem interior_slice (hr : T.Reconstructed) (v : Fin 2 → T.Tag)
    (h : Fin 2 → ℝ) (hh : StrictMono h) (z : ℂ) (hz : 0 < z.im) :
    Measurable fun x : Points 2 => T.continuation v
      (fun i => (time (x i) : ℂ) + z * h i) (Hierarchy.spatialPoints x) := by
  let L (x : Points 2) : Fin 2 → ℂ := fun i => (time (x i) : ℂ) + z * h i
  have hc : Continuous L := by unfold L time; fun_prop
  have tube (x : Points 2) : L x ∈ Hierarchy.orderedTube 2 := by
    show StrictMono fun i => (L x i).im
    intro i j hij
    simpa [L] using mul_lt_mul_of_pos_left (hh hij) hz
  have sp : Continuous (Hierarchy.spatialPoints (n := 2)) := by
    unfold Hierarchy.spatialPoints spatial
    apply continuous_pi
    intro i
    apply (PiLp.continuous_toLp _ _).comp
    apply continuous_pi
    intro j
    fun_prop
  exact (continuation_joint hr v).comp ((hc.subtype_mk tube).prodMk sp).measurable

end ImaginaryRoot

open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open Filter MeasureTheory
open scoped Topology

theorem OMA.solution : OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1_H3_R1_H2_R2.H1 := by
  intro g C order T _ _ _ _ hT _ _
  dsimp only
  intro z hz
  apply Measurable.aestronglyMeasurable
  apply ImaginaryRoot.interior_slice hT.reconstruction (fun _ : Fin 2 => ⟨4,T.centeredTrace⟩)
    ![-1,1] _ z hz
  rw [Fin.strictMono_iff_lt_succ]
  intro i
  fin_cases i
  norm_num
