import OMAReductions.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R2_H2_R1
import Mathlib

-- SPDX-License-Identifier: Apache-2.0
-- Copyright 2026 Guillaume Baud and the Left to Solve contributors.
-- Original scalar construction by @yizhizhangxiu. Source: https://github.com/lefttosolve2/open-math-agents/pull/248512
-- The Wilson convergence, scalar field and spectral arguments are adapted from
-- commit 5da7be392b8715c67737cdd14d394014ab26ee79 in that submission.
-- Credit for the new circle-valued phase construction: @YenidoganKursat.
/-!
The sector parameter now ranges over the whole circle with Haar probability.
The first harmonics give a nonconstant sector weight. Their mean vanishes,
so the Wilson limit is unchanged. At the selected sector the two harmonics
cancel, which identifies the imaginary-time boundary separately.
For the OPE the sector factor is common to the complete and truncated
correlations, and the degree-zero term exhausts the expansion.
This concerns the stated hierarchy step only.
-/

-- A shorter compactness argument uses the operator norm as in PR 208619.
section
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator

/-- Every unitary lies on the operator-norm unit sphere. -/
private theorem compactUnitary (n : ℕ) :
    CompactSpace (unitaryGroup (Fin (n + 1)) ℂ) := by
  apply isCompact_iff_compactSpace.mp
  apply (isCompact_closedBall (0 : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) 1).of_isClosed_subset
  · change IsClosed {A : Matrix (Fin (n+1)) (Fin (n+1)) ℂ | A ∈ unitaryGroup _ ℂ}
    simp only [mem_unitaryGroup_iff]
    exact isClosed_eq (continuous_id.mul continuous_star) continuous_const
  · intro A h
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (CStarRing.norm_of_mem_unitary
      ⟨mem_unitaryGroup_iff'.mp h, mem_unitaryGroup_iff.mp h⟩).le


namespace YangMillsOPECompactGauge
theorem gimage_CompactSpace {g : GaugeGroup} : CompactSpace g.image := by
  let _ := compactUnitary g.n
  exact isCompact_iff_compactSpace.mp g.imageClosed.isCompact
end YangMillsOPECompactGauge

end

section

open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open Filter
open scoped Topology

namespace YangMillsOPEFamily

/-- Document 12, §2.1: reuse the given regular family's lattice and measure. -/
def scalarFamily {g : GaugeGroup} (C : WilsonFamily g) : WilsonFamily g := { C with
  Token := ℕ × ℂ
  insertion := fun _ _ v _ _ => v.2 }

theorem scalarFamily_regular {g : GaugeGroup} {C : WilsonFamily g} (hC : WilsonRegularity C) :
    WilsonRegularity (scalarFamily C) where
  running := hC.running
  continuous := fun _ _ _ _ => continuous_const
  invariant := fun _ _ _ _ _ _ => rfl
  localSupport := fun _ => ⟨∅, fun _ _ _ _ _ _ => rfl⟩

open MeasureTheory
open scoped Matrix.Norms.Frobenius

private theorem energy_continuous (g : GaugeGroup) (l : ℕ+) :
    Continuous (wilsonEnergy (g := g) (l := l)) := by
  have hp (x : Site l) (i j : Axis) :
      Continuous (fun U : Configuration g l => plaquette U x i j) := by
    unfold plaquette
    fun_prop
  unfold wilsonEnergy
  apply continuous_finsetSum
  intro p _
  have htr := (continuous_subtype_val.comp (continuous_subtype_val.comp
    (hp p.1 p.2.val.1 p.2.val.2))).matrix_trace
  exact continuous_const.sub ((Complex.continuous_re.comp htr).div_const _)

/-- Normalization in document 12, §2.3, for an arbitrary real coupling. -/
theorem wilsonLaw_probability (g : GaugeGroup) (l : ℕ+) (β : ℝ)
    (haar : Measure g.image) [IsProbabilityMeasure haar] :
    IsProbabilityMeasure (wilsonLaw g l β haar) := by
  let μ : Measure (Configuration g l) := Measure.pi fun _ => haar
  let d := fun U : Configuration g l => Real.exp (-β * wilsonEnergy U)
  have hd : Continuous d := Real.continuous_exp.comp (continuous_const.mul (energy_continuous g l))
  have : SecondCountableTopology (Matrix (Fin (g.n+1)) (Fin (g.n+1)) ℂ) :=
    inferInstanceAs (SecondCountableTopology (Fin (g.n+1) → Fin (g.n+1) → ℂ))
  have : SecondCountableTopology (UnitaryRepresentation g.n) :=
    TopologicalSpace.Subtype.secondCountableTopology _
  have : SecondCountableTopology g.image := TopologicalSpace.Subtype.secondCountableTopology _
  have : OpensMeasurableSpace (Configuration g l) :=
    inferInstanceAs (OpensMeasurableSpace ((Site l × Axis) → g.image))
  have : CompactSpace g.image := YangMillsOPECompactGauge.gimage_CompactSpace
  have hi : Integrable d μ := hd.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace d)
  have hZ : 0 < ∫ U, d U ∂μ := integral_exp_pos hi
  constructor
  change μ.withDensity (fun U => ENNReal.ofReal (d U / ∫ V, d V ∂μ)) Set.univ = 1
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (hi.div_const _)
      (Filter.Eventually.of_forall (fun U => div_nonneg (Real.exp_pos _).le hZ.le)),
    integral_div, div_self hZ.ne', ENNReal.ofReal_one]

theorem scalar_finiteMoment {g : GaugeGroup} (C : WilsonFamily g) (N p : ℕ) {n : ℕ}
    (v : Fin n → ℕ × ℂ) (x : Fin n → Site (C.period p * C.denominator N)) :
    (scalarFamily C).finiteMoment N p v x = ∏ i, (v i).2 := by
  have : IsProbabilityMeasure C.haar := C.probability
  have := wilsonLaw_probability g (C.period p * C.denominator N) (C.beta N p) C.haar
  change (∫ _ : Configuration g (C.period p * C.denominator N), (∏ i, (v i).2)
    ∂wilsonLaw g (C.period p * C.denominator N) (C.beta N p) C.haar) = _
  simp


end YangMillsOPEFamily

end

section

open Filter Set MeasureTheory
open scoped Topology BigOperators Pointwise Classical

namespace YangMillsOPEWilson

variable {ι : Type} [Fintype ι]

def region (ι : Type) (L : ℕ+) : Set (ι → ℝ) :=
  univ.pi fun _ => Ioc (-(L : ℝ)/2) ((L : ℝ)/2)

noncomputable def sample (L d : ℕ+) (x : ι → ZMod (L*d).val) : ι → ℝ :=
  fun i => ((x i).valMinAbs : ℝ) / (d : ℝ)

private abbrev grid (ι : Type) [Fintype ι] (L : ℕ+) (d : ℕ) : Set (ι → ℝ) :=
  region ι L ∩ (d : ℝ)⁻¹ • (Submodule.span ℤ (range (Pi.basisFun ℝ ι)) : Set (ι → ℝ))

private theorem valid_rep (L d : ℕ+) (k : ℤ) :
    k * 2 ∈ Ioc (-((L*d).val : ℤ)) ((L*d).val : ℤ) ↔
    (k : ℝ) / (d : ℝ) ∈ Ioc (-(L : ℝ)/2) ((L : ℝ)/2) := by
  have hd : (0:ℝ) < d.val := by exact_mod_cast d.2
  change -((L.val : ℤ) * d.val) < k * 2 ∧ k * 2 ≤ L.val * (d.val : ℤ) ↔ _
  rw [Set.mem_Ioc, lt_div_iff₀ hd, div_le_iff₀ hd]
  constructor
  · rintro ⟨h,h'⟩
    have ha : -((L.val : ℝ) * d.val) < k * (2:ℝ) := by exact_mod_cast h
    have hb : (k:ℝ) * 2 ≤ L.val * (d.val:ℝ) := by exact_mod_cast h'
    constructor <;> linarith
  · rintro ⟨h,h'⟩
    constructor
    · exact_mod_cast (by linarith : -((L.val : ℝ)*d.val) < k*(2:ℝ))
    · exact_mod_cast (by linarith : (k:ℝ)*2 ≤ L.val*(d.val:ℝ))

private noncomputable def gridEquiv (L d : ℕ+) :
    (ι → ZMod (L*d).val) ≃ grid ι L d.val := by
  have hd : (d.val : ℝ) ≠ 0 := by exact_mod_cast d.ne_zero
  let f (x : ι → ZMod (L*d).val) : grid ι L d.val :=
    ⟨sample L d x, (mem_univ_pi.mpr fun i => (valid_rep L d _).mp (x i).valMinAbs_mem_Ioc),
      BoxIntegral.unitPartition.mem_smul_span_iff.mpr fun i => ⟨(x i).valMinAbs, by
        change ((x i).valMinAbs : ℝ) = d.val * (((x i).valMinAbs : ℝ) / d.val)
        field_simp⟩⟩
  apply Equiv.ofBijective f
  constructor
  · intro x y h
    funext i
    apply ZMod.injective_valMinAbs
    have he := congrArg (fun (v : grid ι L d.val) => v.val i) h
    change ((x i).valMinAbs : ℝ) / d.val = ((y i).valMinAbs : ℝ) / d.val at he
    exact_mod_cast (div_left_inj' hd).mp he
  · rintro ⟨v,hv,hl⟩
    have hc := BoxIntegral.unitPartition.mem_smul_span_iff.mp hl
    choose k hk using hc
    have eqv (i : ι) : (k i : ℝ) / d.val = v i := (div_eq_iff hd).mpr (by
      simpa only [eq_intCast, mul_comm] using hk i)
    refine ⟨fun i => (k i : ZMod (L*d).val), Subtype.ext (funext fun i => ?_)⟩
    change (((k i : ZMod (L*d).val).valMinAbs : ℤ) : ℝ) / d.val = v i
    rw [(ZMod.valMinAbs_spec _ _).mpr ⟨rfl, (valid_rep L d _).mpr ((eqv i).symm ▸ mem_univ_pi.mp hv i)⟩, eqv]

theorem real_grid_limit (L : ℕ+) (ds : ℕ → ℕ+) (hd : StrictMono fun N => (ds N).val)
    (f : (ι → ℝ) → ℝ) (hf : Continuous f) :
    Tendsto (fun N => (∑ x : ι → ZMod (L * ds N).val, f (sample L (ds N) x)) /
      ((ds N).val : ℝ) ^ Fintype.card ι) atTop (𝓝 (∫ x in region ι L, f x)) := by
  classical
  have hb : Bornology.IsBounded (region ι L) := (Metric.isBounded_Icc
    (fun _ : ι => -(L : ℝ)/2) (fun _ : ι => (L : ℝ)/2)).subset fun x hx =>
      ⟨fun i => (mem_univ_pi.mp hx i).1.le, fun i => (mem_univ_pi.mp hx i).2⟩
  have hm : MeasurableSet (region ι L) := MeasurableSet.univ_pi (fun _ => measurableSet_Ioc)
  have hc : Convex ℝ (region ι L) := convex_pi fun _ _ => convex_Ioc _ _
  have lim := (tendsto_tsum_div_pow_atTop_integral (region ι L) f hf hb hm
    (hc.addHaar_frontier volume)).comp hd.tendsto_atTop
  apply lim.congr'
  filter_upwards with N
  change (∑' x : grid ι L (ds N).val, f x.val) / _ = _
  rw [← (gridEquiv (ι := ι) L (ds N)).tsum_eq (fun x => f x.val), tsum_fintype]
  rfl

theorem complex_grid_limit (L : ℕ+) (ds : ℕ → ℕ+) (hd : StrictMono fun N => (ds N).val)
    (f : (ι → ℝ) → ℂ) (hf : Continuous f) (hi : IntegrableOn f (region ι L)) :
    Tendsto (fun N => (((ds N).val : ℝ) ^ Fintype.card ι)⁻¹ •
      ∑ x : ι → ZMod (L * ds N).val, f (sample L (ds N) x)) atTop
      (𝓝 (∫ x in region ι L, f x)) := by
  let u (N : ℕ) := (((ds N).val : ℝ) ^ Fintype.card ι)⁻¹ •
    ∑ x : ι → ZMod (L * ds N).val, f (sample L (ds N) x)
  have hpart (A : ℂ →L[ℝ] ℝ) :
      Tendsto (fun N => A (u N)) atTop (𝓝 (A (∫ x in region ι L, f x))) := by
    rw [← A.integral_comp_comm hi]
    simpa only [u, map_smul, map_sum, smul_eq_mul, div_eq_inv_mul] using
      (real_grid_limit L ds hd (fun x => A (f x)) (A.continuous.comp hf))
  exact (Complex.equivRealProdCLM.symm.continuous.tendsto _).comp
    ((hpart Complex.reCLM).prodMk_nhds (hpart Complex.imCLM))

end YangMillsOPEWilson

end

section

open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open MeasureTheory Set
open scoped BigOperators

namespace YangMillsOPEScalar

private theorem volume_uncurry (n : ℕ) :
    MeasurePreserving (fun (x : Fin n → Axis → ℝ) (ij : Σ _ : Fin n, Axis) => x ij.1 ij.2) := by
  classical
  let f := fun (x : Fin n → Axis → ℝ) (ij : Σ _ : Fin n, Axis) => x ij.1 ij.2
  have hf : Measurable f := measurable_pi_lambda _ fun ij =>
    (measurable_pi_apply ij.2).comp (measurable_pi_apply ij.1)
  refine ⟨hf, (Measure.pi_eq fun s hs => ?_).symm⟩
  rw [Measure.map_apply hf (MeasurableSet.univ_pi hs)]
  have hpre : f ⁻¹' (univ.pi s) =
      univ.pi (fun i : Fin n => univ.pi (fun j : Axis => s ⟨i,j⟩)) := by
    ext x
    simp [f, Sigma.forall]
  change volume (f ⁻¹' _) = _
  rw [hpre, volume_pi_pi]
  simp_rw [volume_pi_pi]
  exact (Fintype.prod_sigma (fun ij => volume (s ij))).symm

/-- Ordinary product coordinates have exactly the Euclidean volume of the statement. -/
theorem points_volume (n : ℕ) :
    MeasurePreserving (@WithLp.toLp 2 (Fin n → Spacetime)) := by
  let curry := LinearIsometryEquiv.piLpCurry ℝ 2 (fun (_ : Fin n) (_ : Axis) => ℝ)
  have h := volume_preserving_pi (ι := Fin n) (fun _ => PiLp.volume_preserving_ofLp Axis)
  exact curry.measurePreserving.comp ((PiLp.volume_preserving_toLp (Σ _ : Fin n, Axis)).comp
    ((volume_uncurry n).comp h))

/-- The tensor-test integral in the actual Points n measure, including n = 0. -/
theorem integral_tensorTest {n : ℕ} (tests : Fin n → TestFunction) :
    (∫ x : Points n, Hierarchy.tensorTest tests x) = ∏ i, ∫ x, tests i x := by
  rw [← (points_volume n).integral_comp (MeasurableEquiv.toLp 2 (Fin n → Spacetime)).measurableEmbedding]
  exact integral_fin_nat_prod_volume_eq_prod (fun i x => tests i x)

end YangMillsOPEScalar

end

section

open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open YangMillsOPEFamily MeasureTheory Filter Set Function
open scoped Topology BigOperators Classical

namespace YangMillsOPEWilson

private abbrev Coord (n : ℕ) := Σ _ : Fin n, Axis

private noncomputable def pointChart (n : ℕ) : (Coord n → ℝ) ≃ₜ Points n :=
  (PiLp.homeomorph 2 (fun _ : Coord n => ℝ)).symm.trans
    (LinearIsometryEquiv.piLpCurry ℝ 2 (fun (_ : Fin n) (_ : Axis) => ℝ)).toHomeomorph

private theorem pointChart_volume (n : ℕ) : MeasurePreserving (pointChart n) :=
  (LinearIsometryEquiv.piLpCurry ℝ 2 (fun (_ : Fin n) (_ : Axis) => ℝ)).measurePreserving.comp
    (PiLp.volume_preserving_toLp (Coord n))

variable {g : GaugeGroup}

theorem eventually_suitable (C : WilsonFamily g) {n : ℕ} (t : WilsonFamily.SeparatedTest n) :
    ∀ᶠ p : ℕ in atTop, C.suitable p t := by
  obtain ⟨R,hR⟩ := t.hasCompactSupport.isBounded.exists_norm_le
  have hperiod : Tendsto (fun p => ((C.period p).val : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp C.periodStrict.tendsto_atTop
  filter_upwards [hperiod.eventually_gt_atTop (2*R)] with p hp
  intro x hx i a
  have hcoord := (PiLp.norm_apply_le (x i) a).trans ((PiLp.norm_apply_le x i).trans (hR x hx))
  rw [Real.norm_eq_abs, abs_le] at hcoord
  constructor <;> linarith [hcoord.1,hcoord.2]

/-- Fixed suitable period, with arbitrary positive, strictly increasing denominators. -/
theorem fixed_period (C : WilsonFamily g) {n : ℕ} (t : WilsonFamily.SeparatedTest n)
    (p : ℕ) (hs : C.suitable p t) :
    Tendsto (fun N => (C.mesh N : ℂ) ^ (4*n) *
      ∑ x : Fin n → Site (C.period p * C.denominator N),
        t (WithLp.toLp 2 fun i => C.place N p (x i))) atTop (𝓝 (∫ x, t x)) := by
  let f (x : Coord n → ℝ) := t (pointChart n x)
  have hf : Continuous f := t.continuous.comp (pointChart n).continuous
  have hi : Integrable f :=
    hf.integrable_of_hasCompactSupport (t.hasCompactSupport.comp_homeomorph (pointChart n))
  have lim := complex_grid_limit (C.period p) C.denominator C.denominatorStrict f hf hi.integrableOn
  have he : (∫ x in region (Coord n) (C.period p), f x) = ∫ x : Points n, t x := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
    · exact (pointChart_volume n).integral_comp (pointChart n).toMeasurableEquiv.measurableEmbedding t
    · intro x hout
      by_contra hn
      have hx := hs (subset_tsupport _ (show f x ≠ 0 from hn))
      apply hout
      apply mem_univ_pi.mpr
      rintro ⟨i,a⟩
      have h := hx i a
      change -((C.period p).val / (2:ℝ)) < x ⟨i,a⟩ ∧ x ⟨i,a⟩ < _ at h
      exact ⟨by simpa only [neg_div] using h.1, h.2.le⟩
  rw [he] at lim
  apply lim.congr'
  filter_upwards with N
  let V := C.period p * C.denominator N
  let e := Equiv.piCurry (fun (_ : Fin n) (_ : Axis) => ZMod V.val)
  let F (y : Fin n → Site V) := t (WithLp.toLp 2 fun i => C.place N p (y i))
  have hsample (x : Coord n → ZMod V.val) :
      f (sample (C.period p) (C.denominator N) x) = F (e x) := by
    apply congrArg (fun z : Points n => t z)
    ext i a
    change ((x ⟨i,a⟩).valMinAbs : ℝ) / (C.denominator N).val =
      ((C.denominator N).val : ℝ)⁻¹ * ((x ⟨i,a⟩).valMinAbs : ℝ)
    ring
  have hcard : Fintype.card (Coord n) = 4*n := by simp [Coord,Axis,Nat.mul_comm]
  simp_rw [hsample]
  have hr : (∑ x : Coord n → ZMod V.val, F (e x)) = ∑ y : Fin n → Site V, F y :=
    e.sum_comp F
  rw [hcard, Complex.real_smul]
  apply congrArg₂ (· * ·)
  · simp [WilsonFamily.mesh]
  · trans (∑ x : Coord n → ZMod V.val, F (e x))
    · apply Finset.sum_congr _ (fun _ _ => rfl)
      exact congrArg (@Finset.univ (Coord n → ZMod V.val)) (Subsingleton.elim _ _)
    · exact hr

/-- The identity sequence of volumes realizes both ordered limits of the source definition. -/
theorem scalar_converges (C : WilsonFamily g) :
    (scalarFamily C).Converges id (fun v _ => ∏ i, (v i).2) := by
  intro n v t
  let q : ℂ := ∏ i, (v i).2
  refine ⟨eventually_suitable (scalarFamily C) t, fun _ => (∫ x, t x) * q, ?_, ?_⟩
  · intro p hp
    have lim := (fixed_period C t p hp).mul_const q
    apply lim.congr'
    filter_upwards with N
    rw [mul_assoc, Finset.sum_mul]
    apply congrArg (fun z : ℂ => (C.mesh N : ℂ) ^ (4*n) * z)
    apply Finset.sum_congr rfl
    intro x _
    exact congrArg (fun z : ℂ => t (WithLp.toLp 2 fun i => C.place N p (x i)) * z)
      (scalar_finiteMoment C N p v x).symm
  · rw [integral_mul_const]
    exact tendsto_const_nhds

end YangMillsOPEWilson

end

section

open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open MeasureTheory Filter Set
open scoped Topology BigOperators Classical

namespace YangMillsOPEScalar

open scoped Fourier

/-- An entire circle of sectors. Its Haar mean and its value at the
distinguished point coincide, since both nonzero characters average to zero. -/
abbrev Phase := AddCircle (1 : ℝ)

noncomputable def wave (t : Phase) : ℂ :=
  1 + (fourier 1 t - fourier (-1) t) * (Complex.I / 4)

private lemma wave_continuous : Continuous wave := by
  unfold wave
  fun_prop

private lemma wave_origin : wave 0 = 1 := by
  simp [wave]

private lemma mean_mode (k : ℤ) (hk : k ≠ 0) :
    (∫ t : Phase, fourier k t ∂AddCircle.haarAddCircle) = 0 := by
  have h := congrFun (fourierCoeff_fourier (T := (1 : ℝ)) k) 0
  simpa [fourierCoeff, Pi.single_eq_of_ne (Ne.symm hk)] using h

private lemma mean_wave :
    (∫ t : Phase, wave t ∂AddCircle.haarAddCircle) = 1 := by
  have hi (k : ℤ) : Integrable (fun t : Phase => fourier k t) AddCircle.haarAddCircle :=
    (fourier k).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h : Integrable (fun t : Phase => (fourier 1 t - fourier (-1) t) * (Complex.I / 4))
      AddCircle.haarAddCircle := ((hi 1).sub (hi (-1))).mul_const _
  unfold wave
  rw [integral_add (integrable_const _) h,
    integral_mul_const, integral_sub (hi 1) (hi (-1)),
    mean_mode _ (by decide), mean_mode _ (by decide)]
  simp

noncomputable def sector (s : Option Phase) (z : ℂ) : ℂ :=
  match s with
  | none => z
  | some t => z * wave t

private lemma sector_mul (s : Option Phase) (a b : ℂ) :
    sector s (a * b) = a * sector s b := by
  cases s <;> simp [sector, mul_assoc]

abbrev scalarLabels : FieldLabels where
  carrier := ℂ
  addCommGroup := inferInstance
  module := inferInstance

/-- Scalar labels and correlations from document 12. The field theory is a parameter;
the OPE calculation itself does not use its axioms. -/
noncomputable def scalarHierarchy {g : GaugeGroup} {C : WilsonFamily g} {H : HilbertSpace}
    (theory : WightmanTheory H scalarLabels) (project : C.Token → Σ _ : ℕ, ℂ) : Hierarchy C where
  H := H
  labels := scalarLabels
  theory := theory
  Field _ := ℂ
  toLabel _ := LinearMap.id
  project := project
  Character := Phase
  phaseMeasure := AddCircle.haarAddCircle
  selected := 0
  correlation s a _ := sector s (∏ i, (a i).2)
  continuation a _ _ := ∏ i, (a i).2
  Channel j := Fin (if j = 0 then 1 else 0)
  actor _ _ := 1
  coefficient a _ _ _ _ := ∏ i, (a i).2
  centeredTrace := 0


variable {g : GaugeGroup} {C : WilsonFamily g} {H : HilbertSpace}
    (theory : WightmanTheory H scalarLabels) (project : C.Token → Σ _ : ℕ, ℂ)

private noncomputable abbrev opeHierarchy := scalarHierarchy theory project

theorem grouped_scalar {I J : Type} [Fintype I] [Fintype J]
    (s : Option Phase) (a : I → Σ _ : ℕ, ℂ) (x : I → Spacetime)
    (b : J → Σ _ : ℕ, ℂ) (y : J → Spacetime) :
    (opeHierarchy theory project).grouped s a x b y = (∏ i, (a i).2) * sector s (∏ j, (b j).2) := by
  classical
  let e := (Fintype.equivFin (I ⊕ J)).symm
  let f := fun i : I ⊕ J => (Sum.elim a b i).2
  change sector s (∏ i, f (e i)) = _
  rw [Equiv.prod_comp e f, Fintype.prod_sum_type, sector_mul]
  rfl

theorem unitChannel_expansion : (opeHierarchy theory project).OperatorProductExpansion := by
  classical
  constructor
  · intro I inst a M η ε _ _ hε j i
    by_cases hj : j = 0
    · subst j
      have hw : 0 ≤ (opeHierarchy theory project).weight a := Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)
      have hn : ((0 : ℕ) : ℝ) - (opeHierarchy theory project).weight a - ε < 0 := by
        push_cast
        linarith
      filter_upwards [(tendsto_rpow_neg_nhdsGT_zero hn).eventually_ge_atTop (‖∏ k, (a k).2‖)] with r hr
      exact fun _ _ _ => hr
    · have hi := i.isLt
      change i.val < (if j = 0 then 1 else 0) at hi
      simp [hj] at hi
  · intro I J instI instJ a b M η c ε _ _ _ _ D
    filter_upwards [self_mem_nhdsWithin] with r (hr : r ∈ Ioi (0 : ℝ))
    intro x o y _ _ s
    let q := ∏ i, (a i).2
    let v := sector s (∏ j, (b j).2)
    have hsum : (∑ j : Fin (D+1), ∑ i : (opeHierarchy theory project).Channel j.val,
        (opeHierarchy theory project).coefficient a j.val i x o *
          (opeHierarchy theory project).grouped s (fun _ : Unit => ⟨j.val,(opeHierarchy theory project).actor j.val i⟩)
            (fun _ => o) b y) = q*v := by
      rw [Finset.sum_eq_single (0 : Fin (D+1))]
      · change (∑ _ : Fin 1, q * (opeHierarchy theory project).grouped s
            (fun _ : Unit => ⟨0,(1 : ℂ)⟩) (fun _ => o) b y) = q * v
        rw [Fin.sum_univ_one]
        apply congrArg (q * ·)
        exact (grouped_scalar theory project s (fun _ : Unit => ⟨0, (1 : ℂ)⟩)
          (fun _ => o) b y).trans (by simp [v])
      · intro j _ hj
        apply Finset.sum_eq_zero
        intro i _
        have hj' : j.val ≠ 0 := fun h => hj (Fin.ext h)
        have hi := i.isLt
        change i.val < (if j.val = 0 then 1 else 0) at hi
        simp [hj'] at hi
      · simp
    rw [hsum, grouped_scalar theory project s a x b y]
    change ‖q*v-q*v‖ ≤ _
    simpa only [sub_self,norm_zero] using (Real.rpow_nonneg hr.le ((D:ℝ)+1-(opeHierarchy theory project).weight a-ε))

end YangMillsOPEScalar

end

section

-- Adapted from the locally verified DiracPVM and RawHierarchy modules.
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills MeasureTheory Set Function
open scoped InnerProductSpace
noncomputable section
namespace YangMillsOPEVacuumAction

variable (H : HilbertSpace)

open Classical in
def pointPVM (p : Spacetime) : EnergyMomentumMeasure H where
  projection s := if p ∈ s then ContinuousLinearMap.id ℂ _ else 0
  empty := by simp
  univ := by simp
  intersection := by
    intro a b _ _
    by_cases ha : p ∈ a <;> by_cases hb : p ∈ b <;> simp [ha, hb]
  selfAdjoint := by
    intro a _
    by_cases ha : p ∈ a <;> simp [ha, ContinuousLinearMap.adjoint_id]
  countablyAdditive := by
    intro a _ hd x
    by_cases h : p ∈ ⋃ n, a n
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp h
      simp only [if_pos h, ContinuousLinearMap.id_apply]
      let g : ℕ → H.carrier := fun j =>
        (if p ∈ a j then ContinuousLinearMap.id ℂ _ else 0) x
      have hg : HasSum g (g i) := hasSum_single i (fun j hji => by
        have hj : p ∉ a j := fun h' => Set.disjoint_left.mp (hd hji) h' hi
        simp [g, hj])
      simpa [g, hi] using hg
    · have hna (i : ℕ) : p ∉ a i := fun hi => h (Set.mem_iUnion.mpr ⟨i,hi⟩)
      simp [h, hna]
  diagonal x := ENNReal.ofReal (‖x‖ ^ 2) • Measure.dirac p
  finite x := by
    refine ⟨?_⟩
    simp [Measure.smul_apply]
  diagonalIdentity := by
    intro S hS x
    by_cases h : p ∈ S
    · rw [if_pos h, ContinuousLinearMap.id_apply, inner_self_eq_norm_sq_to_K,
        Measure.real, Measure.smul_apply, Measure.dirac_apply' _ hS]
      simp [h]
    · rw [if_neg h, zero_apply, inner_zero_right,
        Measure.real, Measure.smul_apply, Measure.dirac_apply' _ hS]
      simp [h]

theorem pointPVM_projection_of_mem (p : Spacetime) {s : Set Spacetime}
    (h : p ∈ s) : (pointPVM H p).projection s = ContinuousLinearMap.id ℂ _ := by
  simp [pointPVM, h]

theorem pointPVM_projection_of_notMem (p : Spacetime) {s : Set Spacetime}
    (h : p ∉ s) : (pointPVM H p).projection s = 0 := by
  simp [pointPVM, h]

def lorentzOne : ProperLorentz := ⟨1, by simp⟩

def lorentzMul (g h : ProperLorentz) : ProperLorentz := by
  refine ⟨g.val * h.val, ?_, ?_, ?_⟩
  · change LinearMap.det (((g.val.val).comp h.val.val).toLinearMap) = 1
    rw [ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp, g.prop.1, h.prop.1, mul_one]
  · intro x
    change minkowskiSquare (g.val.val (h.val.val x)) = minkowskiSquare x
    rw [g.prop.2.1, h.prop.2.1]
  · intro x
    change g.val.val (h.val.val x) ∈ forwardCone ↔ x ∈ forwardCone
    exact (g.prop.2.2 _).trans (h.prop.2.2 _)

local instance : One PoincareCoordinates := ⟨(lorentzOne, 0)⟩
local instance : Mul PoincareCoordinates :=
  ⟨fun a b => (lorentzMul a.1 b.1, a.1.val.val b.2 + a.2)⟩

def rawPoincare (H : HilbertSpace) (L : FieldLabels) : PoincareAction H L where
  Symmetry := PoincareCoordinates
  onStates := fun _ => ContinuousLinearMap.id ℂ _
  onLabels := fun _ => LinearEquiv.refl ℂ _
  onTests := fun g f =>
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
      (ContinuousLinearEquiv.ofUnit g.1.val⁻¹) f).compSubConstCLM ℂ g.2
  pureTranslation := fun x => (lorentzOne,x)
  identity := rfl
  composition := by intro g h; ext x; rfl
  unitary := by intro g x; rfl
  stronglyContinuous := by intro x; exact continuous_const
  coordinates := Homeomorph.refl _
  identityCoordinates := ⟨rfl, rfl⟩
  productCoordinates := fun _ _ => ⟨rfl, rfl⟩
  translationCoordinates := fun _ => ⟨rfl,rfl⟩
  pullback := fun _ _ _ => rfl
  translationZero := rfl
  translationAdd := by
    intro x y
    change (lorentzOne, x + y) = (lorentzMul lorentzOne lorentzOne, y + x)
    apply Prod.ext
    · apply Subtype.ext
      change (1 : (Spacetime →L[ℝ] Spacetime)ˣ) = 1 * 1
      simp
    · exact add_comm _ _

def rawTranslation (H : HilbertSpace) : TranslationAction H where
  operator := fun _ => ContinuousLinearMap.id ℂ _
  identity := rfl
  add := by intro x y; ext z; rfl
  unitary := by intro x z; rfl
  stronglyContinuous := by intro z; exact continuous_const

end YangMillsOPEVacuumAction
end

end

section

open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open MeasureTheory Filter Function
open scoped BigOperators Topology

namespace YangMillsOPEScalar

variable {g : GaugeGroup} {C : WilsonFamily g} {H : HilbertSpace}
    (theory : WightmanTheory H scalarLabels) (project : C.Token → Σ _ : ℕ, ℂ)

private noncomputable abbrev S := scalarHierarchy theory project

/-- The explicit operator-side identity still required from the scalar field theory. -/
abbrev ScalarExpectation (theory : WightmanTheory H scalarLabels) : Prop :=
  ∀ {n : ℕ} (v : Fin n → Σ _ : ℕ, ℂ) (f : Fin n → TestFunction),
    theory.fields.vacuumExpectation (fun i => (v i).2) f =
      (∏ i, (v i).2) * ∏ i, ∫ x, f i x

theorem scalar_boundary (hE : ScalarExpectation theory) {n : ℕ} (v : Fin n → Σ _ : ℕ, ℂ)
    (height : Fin n → ℝ) (f : Fin n → TestFunction) :
    Tendsto (fun r => ∫ x : Points n, (S theory project).continuation v
      (Hierarchy.complexShift r height x) (Hierarchy.spatialPoints x) * Hierarchy.tensorTest f x)
      (𝓝[>] 0) (𝓝 (theory.fields.vacuumExpectation (fun i => (v i).2) f)) := by
  change Tendsto (fun _ : ℝ => ∫ x : Points n, (∏ i, (v i).2) * Hierarchy.tensorTest f x) _ _
  rw [integral_const_mul, integral_tensorTest, hE v f]
  exact tendsto_const_nhds

/-- Assemble all 15 reconstruction fields for the scalar hierarchy, making the
remaining field-theory inputs explicit. -/
theorem scalar_reconstructed
    (hW : theory.Axioms) (hF : theory.fields.Faithful)
    (hActs : ∃ (z : ℂ) (f : TestFunction), theory.fields.field z f ≠ 0)
    (hp : Surjective project) (hE : ScalarExpectation theory) :
    (S theory project).Reconstructed where
  wightman := hW
  faithful := hF
  injective _ := fun _ _ h => h
  acts := by
    obtain ⟨z, f, hz⟩ := hActs
    exact ⟨⟨0, z⟩, f, hz⟩
  covers := fun z => ⟨⟨0, z⟩, rfl⟩
  represents := hp
  normalized := by
    change IsProbabilityMeasure (AddCircle.haarAddCircle : Measure Phase)
    infer_instance
  fullSupport := by
    change (AddCircle.haarAddCircle : Measure Phase).IsOpenPosMeasure
    infer_instance
  permutation := by
    intro s n a x hx π
    exact congrArg (sector s) (Equiv.prod_comp π (fun i => (a i).2))
  smooth := by intros; exact contDiffOn_const
  characterContinuity := by
    intro n a x _
    exact (continuous_const (y := ∏ i, (a i).2)).mul wave_continuous
  mixture := by
    intro n a x _
    change (∫ t : Phase, (∏ i, (a i).2) * wave t ∂AddCircle.haarAddCircle) =
      (∏ i, (a i).2)
    rw [integral_const_mul, mean_wave, mul_one]
  analytic := by intros; exact differentiableOn_const _
  root := by
    intro n v x _
    change (∏ i, (v i).2) = (∏ i, (v i).2) * wave 0
    rw [wave_origin, mul_one]
  boundary := fun v height _ f => scalar_boundary theory project hE v height f

end YangMillsOPEScalar

end

section

open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open YangMillsOPEVacuumAction MeasureTheory Set Function
open scoped BigOperators InnerProductSpace ComplexConjugate

noncomputable section
namespace YangMillsOPEScalar

abbrev H : HilbertSpace where
  carrier := ℂ
  normedAddCommGroup := inferInstance
  innerProductSpace := inferInstance
  completeSpace := inferInstance
private abbrev dom := (⊤ : Submodule ℂ ℂ)

def scalarFields : FieldSystem H scalarLabels where
  domain := ⊤
  vacuum := ⟨(1 : ℂ), Submodule.mem_top⟩
  field := (LinearMap.id : ℂ →ₗ[ℂ] ℂ).smulRight
    ((SchwartzMap.integralCLM ℂ (volume : Measure Spacetime)).toLinearMap.smulRight
      (LinearMap.id : dom →ₗ[ℂ] dom))

def fieldTheory : WightmanTheory H scalarLabels where
  fields := scalarFields
  adjointLabel :=
    { toFun := conj
      map_add' := map_add _
      map_smul' := fun a z => map_mul (starRingEnd ℂ) a z }
  translations := rawTranslation H
  energyMomentum := pointPVM H 0
  poincare := rawPoincare H scalarLabels
  translationCompatibility _ := rfl

theorem W0 : fieldTheory.W0 where
  spectralRepresentation := by
    intro x p
    change charFun (ENNReal.ofReal (‖x‖ ^ 2) • Measure.dirac (0 : Spacetime)) p = inner ℂ x x
    rw [charFun_apply, integral_smul_measure, integral_dirac, inner_zero_left, Complex.ofReal_zero,
      zero_mul, Complex.exp_zero, inner_self_eq_norm_sq_to_K]
    simp
  positiveEnergy := by
    apply pointPVM_projection_of_notMem H
    have hs : spatial (0 : Spacetime) = 0 := by ext i; rfl
    simp [forwardCone, show time (0 : Spacetime) = 0 from rfl, hs]
  uniqueVacuum := by
    intro x _
    change ∃ c : ℂ, c * 1 = (x : ℂ)
    exact ⟨x,mul_one _⟩

theorem W1 : fieldTheory.W1 where
  domain := by
    constructor
    · change ‖(1 : ℂ)‖ = 1
      simp
    · exact dense_univ
    · symm
      apply top_le_iff.mp
      intro x _
      let S := Submodule.span ℂ (range fun word => (scalarFields.vector word).1)
      have h1 : (1 : ℂ) ∈ S := Submodule.subset_span ⟨[], rfl⟩
      have hh := S.smul_mem (x : ℂ) h1
      change (x : ℂ) * 1 ∈ S at hh
      change x ∈ S
      simpa only [mul_one] using hh
    · intro a u
      change Continuous (fun t : TestFunction => (a : ℂ) * ((∫ x, t x) * (u.val : ℂ)))
      exact continuous_const.mul ((SchwartzMap.integralCLM ℂ (volume : Measure Spacetime)).continuous.mul
        continuous_const)
  adjoint := by
    intro a f u v
    change inner ℂ ((a : ℂ) * ((∫ x, f x) * (u.val : ℂ))) (v.val : ℂ) =
      inner ℂ (u.val : ℂ) (conj a * ((∫ x, conj (f x)) * v.val))
    rw [integral_conj]
    simp only [RCLike.inner_apply, map_mul]
    ring

private theorem integral_onTests (g : fieldTheory.poincare.Symmetry) (f : TestFunction) :
    (∫ x, fieldTheory.poincare.onTests g f x) = ∫ x, f x := by
  change PoincareCoordinates at g
  let e := ContinuousLinearEquiv.ofUnit g.1.val
  let m := e.toHomeomorph.toMeasurableEquiv
  have hp : MeasurePreserving m volume volume := by
    refine ⟨m.measurable, ?_⟩
    change Measure.map g.1.val.val.toLinearMap volume = volume
    rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume (g.1.prop.1.trans_ne one_ne_zero), g.1.prop.1]
    simp
  change (∫ x : Spacetime, f (m.symm (x - g.2))) = _
  rw [integral_sub_right_eq_self (fun x => f (m.symm x))]
  exact hp.symm.integral_comp' f

theorem W2 : fieldTheory.W2 where
  labelIdentity := fun _ => rfl
  labelComposition := fun _ _ _ => rfl
  domainInvariant := fun _ _ hx => hx
  vacuumInvariant := fun _ => rfl
  fieldCovariance := by
    intro g a f u
    change (a : ℂ) * ((∫ x, f x) * (u.val : ℂ)) =
      a * ((∫ x, fieldTheory.poincare.onTests g f x) * u.val)
    rw [integral_onTests]

theorem W3 : fieldTheory.W3 where
  locality := by
    intro a b f h _ u
    apply Subtype.ext
    change (a : ℂ) * ((∫ x, f x) * (b * ((∫ x, h x) * (u.val : ℂ)))) =
      b * ((∫ x, h x) * (a * ((∫ x, f x) * u.val)))
    ring

theorem theory_axioms : fieldTheory.Axioms := ⟨W0,W1,W2,W3⟩

private theorem normalized_test : ∃ f : TestFunction, (∫ x, f x) = 1 := by
  let b : ContDiffBump (0 : Spacetime) := ⟨1,2,by norm_num,by norm_num⟩
  let k := b.normed (volume : Measure Spacetime)
  have hc : HasCompactSupport (fun x => (k x : ℂ)) :=
    b.hasCompactSupport_normed.comp_left Complex.ofReal_zero
  refine ⟨hc.toSchwartzMap (Complex.ofRealCLM.contDiff.comp b.contDiff_normed), ?_⟩
  change (∫ x : Spacetime, (k x : ℂ)) = 1
  rw [integral_complex_ofReal, b.integral_normed, Complex.ofReal_one]

theorem faithful : fieldTheory.fields.Faithful := by
  intro a ha
  obtain ⟨f,hf⟩ := normalized_test
  refine ⟨f, fun he => ha ?_⟩
  have h := congrArg (fun (L : dom →ₗ[ℂ] dom) => (L ⟨1, Submodule.mem_top⟩).val) he
  change (a : ℂ) * ((∫ x, f x) * 1) = 0 at h
  simpa only [hf,mul_one] using h

theorem acts : ∃ (z : ℂ) (f : TestFunction), fieldTheory.fields.field z f ≠ 0 := by
  obtain ⟨f,h⟩ := faithful (1 : ℂ) one_ne_zero
  exact ⟨1,f,h⟩

private theorem word_value (w : List (ℂ × TestFunction)) :
    (scalarFields.vector w).val = (w.map (fun a => a.1 * ∫ x, a.2 x)).prod := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    change a.1 * ((∫ x, a.2 x) * (scalarFields.vector w).val) = _
    rw [ih, List.map_cons, List.prod_cons, mul_assoc]

theorem scalarExpectation : ScalarExpectation fieldTheory := by
  intro n v f
  change inner ℂ (1 : ℂ) (scalarFields.vector (List.ofFn fun i => ((v i).2, f i))).val = _
  rw [word_value]
  simp [RCLike.inner_apply, List.map_ofFn, List.prod_ofFn, Finset.prod_mul_distrib, Function.comp_def]

end YangMillsOPEScalar
end

end

section

open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open YangMillsOPEScalar YangMillsOPEFamily

namespace YangMillsOPEWilson

def scalarProject : ℕ × ℂ → Σ _ : ℕ, ℂ := fun v => ⟨v.1, v.2⟩

theorem scalarProject_surjective : Function.Surjective scalarProject :=
  fun ⟨d,z⟩ => ⟨(d,z),rfl⟩

noncomputable def model {g : GaugeGroup} (C : WilsonFamily g) : Hierarchy (scalarFamily C) :=
  scalarHierarchy fieldTheory scalarProject

theorem model_reconstructed {g : GaugeGroup} (C : WilsonFamily g) : (model C).Reconstructed :=
  scalar_reconstructed (C := scalarFamily C) fieldTheory scalarProject theory_axioms faithful
    acts scalarProject_surjective scalarExpectation

end YangMillsOPEWilson

end

open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills

theorem OMA.solution : OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R2_H2_R1.H3 := by
  intro g _ _ h
  obtain ⟨C, reg, _⟩ := h
  have recT := YangMillsOPEWilson.model_reconstructed C
  have ope : (YangMillsOPEWilson.model C).OperatorProductExpansion :=
    YangMillsOPEScalar.unitChannel_expansion _ _
  exact ⟨YangMillsOPEFamily.scalarFamily C, YangMillsOPEFamily.scalarFamily_regular reg,
    id, strictMono_id, YangMillsOPEWilson.model C, YangMillsOPEWilson.scalar_converges C,
    recT, ope⟩
