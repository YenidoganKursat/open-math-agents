import NumberTheory.ZetaAndLFunctions.SimpleZeros.Certificate

/-! # From the local estimate to a simple-zero count

The last theorem counts simple critical-line zeros directly in each dyadic interval.
-/

-- Adapted from Rishi Khan and Albert DeWeese, ten-point certificate in
-- https://doi.org/10.5281/zenodo.24166562 (q9-lean-proof.tar.gz).
-- Archive SHA-256 b2ae27d4e444cb0494981b3650521e33679f2a20f3407c53e28f50113ba09dd7.
-- The original source is comparator/Solution/Candidate.lean.
-- Modifications: separate the analysis, finite verification and final estimate,
-- remove challenge scaffolding, use standard kernel checks throughout and
-- keep the stronger simple-zero count before the final weakening.
-- Third-party notices and license texts are reproduced in Window.lean.

set_option autoImplicit true
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

section
/-
Copyright (c) 2026 R. Arun Chandru. Released under Apache-2.0.
Adapted from Samuel Lavery's attempt-016 kernel_limit proof (2026),
Apache-2.0, retaining the imported source's attribution and notices.
Change: expose the uniform bound already proved by gram_close_of,
without a fixed-distance hypothesis. No growing cutoff is substituted
into a theorem whose cutoff was fixed before taking the height limit.


-/
noncomputable section
open Matrix RHLinalg Filter Topology
open Zeta23 Zeta23.ZeroSide Zeta23.ThmD Zeta23Ext.Bridge
namespace Opeth.AMUniformKernel
theorem kernel_limit_uniform (Z : ZeroConfig) :
    ∀ δ > 0, ∀ᶠ T in atTop, ∀ z z' : retained Z (mtParams T) T,
      ‖gram Z (mtParams T) T z z' -
        (Zeta23Ext.Bridge.kfun
          (xret Z (mtParams T) T z - xret Z (mtParams T) T z') : ℂ)‖ ≤ δ := by
  intro δ hδ
  have hP : (paramsOf stdProfile 1).Valid :=
    paramsOf_valid taperProfile_stdProfile one_pos le_rfl
  obtain ⟨T₀, hT₀⟩ := AMW.localHypsCoreAM_eventually hP
  set K : ℝ :=
    (AMW.cAMW (paramsOf stdProfile 1).ϱ / (paramsOf stdProfile 1).w) ^ 2 with hK
  have hK0 : 0 ≤ K := sq_nonneg _
  have hw : 0 < (paramsOf stdProfile 1).w := by linarith [hP.one_le_w]
  filter_upwards [eventually_gt_atTop 0, eventually_w8 hP, AMW.eventually_w32 hP,
    eventually_ge_atTop T₀, (tendsto_L hP).eventually_ge_atTop 1,
    (tendsto_L hP).eventually_ge_atTop
      ((10 * K + 12 * (paramsOf stdProfile 1).w) / δ)]
    with T hT h8 h32 hTT₀ hL1 hLδ
  intro z z'
  have hF := (hT₀ T hTT₀).toCoreW
  have h := gram_close_of hP hT h8 h32 hF Z z z'
  refine h.trans ?_
  set L := (paramsOf stdProfile 1).L T with hLdef
  have hL : 0 < L := by linarith
  have hL4 : L ≤ L ^ 4 := by nlinarith [pow_pos hL 2, pow_pos hL 3]
  have h1 : 10 * K / L ^ 4 ≤ 10 * K / L :=
    div_le_div_of_nonneg_left (by positivity) hL hL4
  have h2 : (10 * K + 12 * (paramsOf stdProfile 1).w) / L ≤ δ := by
    rw [div_le_iff₀ hL]
    have := (div_le_iff₀ hδ).mp hLδ
    linarith
  calc
    10 * K / L ^ 4 + 12 * (paramsOf stdProfile 1).w / L
        ≤ 10 * K / L + 12 * (paramsOf stdProfile 1).w / L := by gcongr
    _ = (10 * K + 12 * (paramsOf stdProfile 1).w) / L := by ring
    _ ≤ δ := h2
end Opeth.AMUniformKernel
end
section
open scoped BigOperators
open Real
noncomputable section
namespace Meshuggah
def sincN (t : ℝ) : ℝ := Real.sinc (π * t)
def phiC (c t : ℝ) : ℝ := t ^ 2 - (max (t - c) 0) ^ 2
def hat (s : ℝ) : ℝ := max 0 (1 - |s|)
end Meshuggah
end
section
open scoped BigOperators
open Real
noncomputable section
namespace Pantera
export Meshuggah (sincN phiC hat)
def sep : ℝ := 17 / 20
def gammaM : ℝ := 13 / 20
def gMaj (u : ℝ) : ℝ := gammaM * (sincN (sep * (u - 1 / 2)) + sincN (sep * (u + 1 / 2))) ^ 2
def LMaj : ℝ := 2 * gammaM / sep * (1 + sincN sep)
end Pantera
end
section
open scoped BigOperators ComplexOrder
open Real
noncomputable section
namespace Pantera
def LMajBound : Prop := LMaj ≤ 179 / 100
def SeparatedBound : Prop :=
  ∀ (ι : Type) [Fintype ι] (y : ι → ℝ) (x : ι → ℝ) (w : ℝ → ℝ),
    (∀ i j, i ≠ j → sep ≤ |y i - y j|) →
    Measurable w → (∀ u, 0 ≤ w u) → (∀ u, w u ≤ gMaj u) →
    ∫ u, w u * (∑ i, ∑ j, x i * x j * Real.cos (2 * π * (y i - y j) * u)) ≤ LMaj * ∑ i, x i ^ 2
end Pantera
end
section
open Real MeasureTheory
namespace Meshuggah.Majorant
def cosPoly {F : Type*} [Field F] (x : F) : ℕ → F
  | 0 => 0
  | n + 1 => cosPoly x n + (-1) ^ n * x ^ (2 * n) / ((2 * n).factorial : F)
def sinPoly {F : Type*} [Field F] (x : F) : ℕ → F
  | 0 => 0
  | n + 1 => sinPoly x n + (-1) ^ n * x ^ (2 * n + 1) / ((2 * n + 1).factorial : F)
def sincPoly {F : Type*} [Field F] (x : F) : ℕ → F
  | 0 => 0
  | n + 1 => sincPoly x n + (-1) ^ n * x ^ (2 * n) / ((2 * n + 1).factorial : F)
section Field
variable {F : Type*} [Field F]
lemma cosPoly_succ (x : F) (n : ℕ) :
    cosPoly x (n + 1) = cosPoly x n + (-1) ^ n * x ^ (2 * n) / ((2 * n).factorial : F) := rfl
lemma sinPoly_succ (x : F) (n : ℕ) :
    sinPoly x (n + 1) = sinPoly x n + (-1) ^ n * x ^ (2 * n + 1) / ((2 * n + 1).factorial : F) :=
  rfl
lemma sincPoly_succ (x : F) (n : ℕ) :
    sincPoly x (n + 1) = sincPoly x n + (-1) ^ n * x ^ (2 * n) / ((2 * n + 1).factorial : F) :=
  rfl
@[simp] lemma cosPoly_zero (x : F) : cosPoly x 0 = 0 := rfl
@[simp] lemma sinPoly_zero (x : F) : sinPoly x 0 = 0 := rfl
@[simp] lemma sincPoly_zero (x : F) : sincPoly x 0 = 0 := rfl
lemma sinPoly_eq_mul_sincPoly (x : F) (n : ℕ) : sinPoly x n = x * sincPoly x n := by
  induction n with
  | zero => simp
  | succ n ih => rw [sinPoly_succ, sincPoly_succ, ih, pow_succ]; ring
end Field
lemma sinPoly_at_zero (n : ℕ) : sinPoly (0 : ℝ) n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sinPoly_succ, ih]; simp
lemma cosPoly_at_zero (n : ℕ) : cosPoly (0 : ℝ) (n + 1) = 1 := by
  induction n with
  | zero => simp [cosPoly_succ]
  | succ n ih => rw [cosPoly_succ, ih]; simp
lemma sincPoly_at_zero (n : ℕ) : sincPoly (0 : ℝ) (n + 1) = 1 := by
  induction n with
  | zero => simp [sincPoly_succ]
  | succ n ih => rw [sincPoly_succ, ih]; simp
lemma cosPoly_abs (x : ℝ) (n : ℕ) : cosPoly |x| n = cosPoly x n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [cosPoly_succ, cosPoly_succ, ih, pow_mul, sq_abs, ← pow_mul]
lemma sincPoly_abs (x : ℝ) (n : ℕ) : sincPoly |x| n = sincPoly x n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sincPoly_succ, sincPoly_succ, ih, pow_mul, sq_abs, ← pow_mul]
lemma hasDerivAt_sinPoly (n : ℕ) (x : ℝ) :
    HasDerivAt (fun y : ℝ => sinPoly y n) (cosPoly x n) x := by
  induction n with
  | zero => exact hasDerivAt_const x (0 : ℝ)
  | succ n ih =>
    have h : HasDerivAt (fun y : ℝ => (-1) ^ n * y ^ (2 * n + 1) / ((2 * n + 1).factorial : ℝ))
        ((-1) ^ n * (((2 * n + 1 : ℕ) : ℝ) * x ^ (2 * n + 1 - 1)) / ((2 * n + 1).factorial : ℝ)) x :=
      ((hasDerivAt_pow (2 * n + 1) x).const_mul ((-1 : ℝ) ^ n)).div_const _
    have h1 : HasDerivAt (fun y : ℝ => (-1) ^ n * y ^ (2 * n + 1) / ((2 * n + 1).factorial : ℝ))
        ((-1) ^ n * x ^ (2 * n) / ((2 * n).factorial : ℝ)) x := by
      refine h.congr_deriv ?_
      have hc : ((2 * n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
      rw [Nat.factorial_succ, Nat.add_sub_cancel, Nat.cast_mul, mul_left_comm,
        mul_div_mul_left _ _ hc]
    exact ih.add h1
lemma hasDerivAt_cosPoly (n : ℕ) (x : ℝ) :
    HasDerivAt (fun y : ℝ => cosPoly y (n + 1)) (-sinPoly x n) x := by
  induction n with
  | zero =>
    have h : (fun y : ℝ => cosPoly y (0 + 1)) = fun _ => (1 : ℝ) := by
      funext y; simp [cosPoly_succ]
    rw [h]
    simpa using hasDerivAt_const x (1 : ℝ)
  | succ n ih =>
    have h : HasDerivAt
        (fun y : ℝ => (-1) ^ (n + 1) * y ^ (2 * n + 1 + 1) / ((2 * n + 1 + 1).factorial : ℝ))
        ((-1) ^ (n + 1) * (((2 * n + 1 + 1 : ℕ) : ℝ) * x ^ (2 * n + 1 + 1 - 1))
          / ((2 * n + 1 + 1).factorial : ℝ)) x :=
      ((hasDerivAt_pow (2 * n + 1 + 1) x).const_mul ((-1 : ℝ) ^ (n + 1))).div_const _
    have h1 : HasDerivAt
        (fun y : ℝ => (-1) ^ (n + 1) * y ^ (2 * n + 1 + 1) / ((2 * n + 1 + 1).factorial : ℝ))
        (-((-1) ^ n * x ^ (2 * n + 1) / ((2 * n + 1).factorial : ℝ))) x := by
      refine h.congr_deriv ?_
      have hc : ((2 * n + 1 + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
      rw [Nat.factorial_succ (2 * n + 1), Nat.add_sub_cancel, Nat.cast_mul, mul_left_comm,
        mul_div_mul_left _ _ hc, pow_succ ((-1 : ℝ)) n]
      ring
    have h2 := ih.add h1
    rw [← neg_add] at h2
    exact h2
private lemma nonneg_of_hasDerivAt {f f' : ℝ → ℝ} (h0 : f 0 = 0)
    (hd : ∀ x, HasDerivAt f (f' x) x) (hpos : ∀ x, 0 ≤ x → 0 ≤ f' x) :
    ∀ x, 0 ≤ x → 0 ≤ f x := by
  intro x hx
  have hmono : MonotoneOn f (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · exact (continuous_iff_continuousAt.mpr fun y => (hd y).continuousAt).continuousOn
    · exact fun y _ => (hd y).differentiableAt.differentiableWithinAt
    · intro y hy
      rw [interior_Ici] at hy
      rw [(hd y).deriv]
      exact hpos y (le_of_lt hy)
  have h := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx
  rw [h0] at h
  exact h
theorem taylor_sign (m : ℕ) :
    (∀ x : ℝ, 0 ≤ x → 0 ≤ (-1 : ℝ) ^ m * (cosPoly x (m + 1) - cos x)) ∧
    (∀ x : ℝ, 0 ≤ x → 0 ≤ (-1 : ℝ) ^ m * (sinPoly x (m + 1) - sin x)) := by
  have step : ∀ m : ℕ, (∀ x : ℝ, 0 ≤ x → 0 ≤ (-1 : ℝ) ^ m * (cosPoly x (m + 1) - cos x)) →
      ∀ x : ℝ, 0 ≤ x → 0 ≤ (-1 : ℝ) ^ m * (sinPoly x (m + 1) - sin x) := by
    intro m hc
    refine nonneg_of_hasDerivAt (f := fun y => (-1 : ℝ) ^ m * (sinPoly y (m + 1) - sin y))
      (f' := fun y => (-1 : ℝ) ^ m * (cosPoly y (m + 1) - cos y)) ?_ ?_ hc
    · simp [sinPoly_at_zero]
    · intro y
      have h : HasDerivAt (fun z : ℝ => (-1 : ℝ) ^ m * (sinPoly z (m + 1) - sin z))
          ((-1 : ℝ) ^ m * (cosPoly y (m + 1) - cos y)) y :=
        ((hasDerivAt_sinPoly (m + 1) y).sub (hasDerivAt_sin y)).const_mul _
      exact h
  induction m with
  | zero =>
    have hc : ∀ x : ℝ, 0 ≤ x → 0 ≤ (-1 : ℝ) ^ 0 * (cosPoly x (0 + 1) - cos x) := by
      intro x _
      have h1 : cosPoly x (0 + 1) = 1 := by rw [cosPoly_succ, cosPoly_zero]; simp
      rw [h1, pow_zero, one_mul]
      linarith [cos_le_one x]
    exact ⟨hc, step 0 hc⟩
  | succ m ih =>
    have hc : ∀ x : ℝ, 0 ≤ x → 0 ≤ (-1 : ℝ) ^ (m + 1) * (cosPoly x (m + 1 + 1) - cos x) := by
      refine nonneg_of_hasDerivAt
        (f := fun y => (-1 : ℝ) ^ (m + 1) * (cosPoly y (m + 1 + 1) - cos y))
        (f' := fun y => (-1 : ℝ) ^ m * (sinPoly y (m + 1) - sin y)) ?_ ?_ ih.2
      · simp [cosPoly_at_zero]
      · intro y
        have h : HasDerivAt (fun z : ℝ => (-1 : ℝ) ^ (m + 1) * (cosPoly z (m + 1 + 1) - cos z))
            ((-1 : ℝ) ^ (m + 1) * (-sinPoly y (m + 1) - -sin y)) y :=
          ((hasDerivAt_cosPoly (m + 1) y).sub (hasDerivAt_cos y)).const_mul _
        refine h.congr_deriv ?_
        rw [pow_succ]
        ring
    exact ⟨hc, step (m + 1) hc⟩
theorem cos_le_cosPoly (x : ℝ) (n : ℕ) : cos x ≤ cosPoly x (2 * n + 1) := by
  have h := (taylor_sign (2 * n)).1 |x| (abs_nonneg x)
  rw [Even.neg_one_pow (even_two_mul n), one_mul, cosPoly_abs, cos_abs] at h
  linarith
theorem sin_le_sinPoly {x : ℝ} (hx : 0 ≤ x) (n : ℕ) : sin x ≤ sinPoly x (2 * n + 1) := by
  have h := (taylor_sign (2 * n)).2 x hx
  rw [Even.neg_one_pow (even_two_mul n), one_mul] at h
  linarith
theorem sinPoly_le_sin {x : ℝ} (hx : 0 ≤ x) (n : ℕ) : sinPoly x (2 * n + 2) ≤ sin x := by
  have h : 0 ≤ (-1 : ℝ) ^ (2 * n + 1) * (sinPoly x (2 * n + 2) - sin x) :=
    (taylor_sign (2 * n + 1)).2 x hx
  rw [Odd.neg_one_pow (odd_two_mul_add_one n)] at h
  linarith
lemma sinc_abs (x : ℝ) : sinc |x| = sinc x := by
  rcases abs_choice x with h | h <;> rw [h]
  exact sinc_neg x
theorem sincPoly_le_sinc (x : ℝ) (n : ℕ) : sincPoly x (2 * n + 2) ≤ sinc x := by
  rw [← sincPoly_abs, ← sinc_abs]
  rcases eq_or_lt_of_le (abs_nonneg x) with h0 | hpos
  · rw [← h0, sinc_zero]
    exact le_of_eq (sincPoly_at_zero (2 * n + 1))
  · rw [sinc_of_ne_zero (ne_of_gt hpos), le_div_iff₀ hpos,
      mul_comm (sincPoly |x| (2 * n + 2)) |x|, ← sinPoly_eq_mul_sincPoly]
    exact sinPoly_le_sin (le_of_lt hpos) n
end Meshuggah.Majorant
end
section
open Real MeasureTheory
open scoped FourierTransform
namespace Pantera.Majorant
lemma sep_pos : 0 < sep := by unfold sep; norm_num
lemma sep_ne_zero : sep ≠ 0 := sep_pos.ne'
lemma gammaM_nonneg : 0 ≤ gammaM := by unfold gammaM; norm_num
lemma sin_eq_mul_sinc (x : ℝ) : sin x = x * sinc x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · rw [sinc_of_ne_zero hx]
    field_simp
lemma sinc_sq_le (x : ℝ) : sinc x ^ 2 ≤ 2 * (1 + x ^ 2)⁻¹ := by
  have h1 : (0 : ℝ) < 1 + x ^ 2 := by positivity
  have hA : sinc x ^ 2 ≤ 1 := by
    calc sinc x ^ 2 = |sinc x| ^ 2 := (sq_abs _).symm
      _ ≤ 1 ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (abs_sinc_le_one x) 2
      _ = 1 := one_pow 2
  have hB : sinc x ^ 2 * x ^ 2 ≤ 1 := by
    have h : sinc x * x = sin x := by rw [mul_comm]; exact (sin_eq_mul_sinc x).symm
    rw [← mul_pow, h]
    exact sin_sq_le_one x
  rw [← div_eq_mul_inv, le_div_iff₀ h1, mul_add, mul_one]
  linarith
lemma gMaj_le (u : ℝ) :
    gMaj u ≤ gammaM * (4 * (1 + (π * sep * (u - 1 / 2)) ^ 2)⁻¹
      + 4 * (1 + (π * sep * (u + 1 / 2)) ^ 2)⁻¹) := by
  unfold gMaj sincN
  rw [show π * (sep * (u - 1 / 2)) = π * sep * (u - 1 / 2) by ring,
    show π * (sep * (u + 1 / 2)) = π * sep * (u + 1 / 2) by ring]
  refine mul_le_mul_of_nonneg_left ?_ gammaM_nonneg
  have h1 := sinc_sq_le (π * sep * (u - 1 / 2))
  have h2 := sinc_sq_le (π * sep * (u + 1 / 2))
  nlinarith [sq_nonneg (sinc (π * sep * (u - 1 / 2)) - sinc (π * sep * (u + 1 / 2)))]
end Pantera.Majorant
namespace Pantera
open Majorant
theorem gMaj_nonneg (u : ℝ) : 0 ≤ gMaj u := mul_nonneg gammaM_nonneg (sq_nonneg _)
theorem continuous_gMaj : Continuous gMaj := by
  have h : Continuous fun u : ℝ =>
      gammaM * (sincN (sep * (u - 1 / 2)) + sincN (sep * (u + 1 / 2))) ^ 2 := by
    unfold sincN
    fun_prop
  exact h
theorem integrable_gMaj : Integrable gMaj := by
  have hne : π * sep ≠ 0 := mul_ne_zero pi_ne_zero sep_ne_zero
  have h1 : Integrable fun x : ℝ => (1 + (π * sep * x) ^ 2)⁻¹ :=
    integrable_inv_one_add_sq.comp_mul_left' hne
  have hm : Integrable fun u : ℝ => (1 + (π * sep * (u - 1 / 2)) ^ 2)⁻¹ :=
    h1.comp_sub_right (1 / 2)
  have hp : Integrable fun u : ℝ => (1 + (π * sep * (u + 1 / 2)) ^ 2)⁻¹ :=
    h1.comp_add_right (1 / 2)
  have hB : Integrable fun u : ℝ => gammaM * (4 * (1 + (π * sep * (u - 1 / 2)) ^ 2)⁻¹
      + 4 * (1 + (π * sep * (u + 1 / 2)) ^ 2)⁻¹) :=
    ((hm.const_mul 4).add (hp.const_mul 4)).const_mul gammaM
  refine hB.mono' continuous_gMaj.aestronglyMeasurable (ae_of_all _ fun u => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (gMaj_nonneg u)]
  exact gMaj_le u
end Pantera
namespace Pantera.Majorant
lemma integrable_gMaj_mul_cos (t : ℝ) :
    Integrable fun u : ℝ => gMaj u * cos (2 * π * t * u) := by
  refine integrable_gMaj.mono' (continuous_gMaj.mul (by fun_prop)).aestronglyMeasurable
    (ae_of_all _ fun u => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gMaj_nonneg u)]
  exact mul_le_of_le_one_right (gMaj_nonneg u) (abs_cos_le_one _)
lemma integrable_gMaj_mul_sin (t : ℝ) :
    Integrable fun u : ℝ => gMaj u * sin (2 * π * t * u) := by
  refine integrable_gMaj.mono' (continuous_gMaj.mul (by fun_prop)).aestronglyMeasurable
    (ae_of_all _ fun u => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gMaj_nonneg u)]
  exact mul_le_of_le_one_right (gMaj_nonneg u) (abs_sin_le_one _)
lemma integral_tri_cos_of_ne {a : ℝ} (ha : a ≠ 0) :
    ∫ t in (0 : ℝ)..sep, (sep - t) * cos (a * t) = (1 - cos (a * sep)) / a ^ 2 := by
  have hd : ∀ t ∈ Set.uIcc (0 : ℝ) sep,
      HasDerivAt (fun y : ℝ => (sep - y) * sin (a * y) / a - cos (a * y) / a ^ 2)
        ((sep - t) * cos (a * t)) t := by
    intro t _
    have hlin : HasDerivAt (fun y : ℝ => a * y) a t := by
      have h := (hasDerivAt_id' t).const_mul a
      rwa [mul_one] at h
    have h1 : HasDerivAt (fun y : ℝ => sep - y) (-1) t := (hasDerivAt_id' t).const_sub sep
    have h2 : HasDerivAt (fun y : ℝ => sin (a * y)) (cos (a * t) * a) t := hlin.sin
    have h3 : HasDerivAt (fun y : ℝ => cos (a * y)) (-sin (a * t) * a) t := hlin.cos
    have h4 : HasDerivAt (fun y : ℝ => (sep - y) * sin (a * y))
        (-1 * sin (a * t) + (sep - t) * (cos (a * t) * a)) t := h1.mul h2
    have h5 : HasDerivAt (fun y : ℝ => (sep - y) * sin (a * y) / a - cos (a * y) / a ^ 2)
        ((-1 * sin (a * t) + (sep - t) * (cos (a * t) * a)) / a
          - (-sin (a * t) * a) / a ^ 2) t := (h4.div_const a).sub (h3.div_const (a ^ 2))
    refine h5.congr_deriv ?_
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous fun t : ℝ => (sep - t) * cos (a * t)).intervalIntegrable _ _)]
  simp only [mul_zero, sin_zero, cos_zero]
  ring
lemma integral_tri_cos (a : ℝ) :
    ∫ t in (0 : ℝ)..sep, (sep - t) * cos (a * t) = sep ^ 2 / 2 * sinc (a * sep / 2) ^ 2 := by
  rcases eq_or_ne a 0 with rfl | ha
  · have hd : ∀ t ∈ Set.uIcc (0 : ℝ) sep,
        HasDerivAt (fun y : ℝ => sep * y - y * y / 2) ((sep - t) * cos (0 * t)) t := by
      intro t _
      have h1 : HasDerivAt (fun y : ℝ => sep * y) (sep * 1) t := (hasDerivAt_id' t).const_mul sep
      have h2 : HasDerivAt (fun y : ℝ => y * y) (1 * t + t * 1) t :=
        (hasDerivAt_id' t).mul (hasDerivAt_id' t)
      have h3 : HasDerivAt (fun y : ℝ => sep * y - y * y / 2)
          (sep * 1 - (1 * t + t * 1) / 2) t := h1.sub (h2.div_const 2)
      refine h3.congr_deriv ?_
      rw [zero_mul, cos_zero]
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop : Continuous fun t : ℝ => (sep - t) * cos (0 * t)).intervalIntegrable _ _)]
    simp only [zero_mul, zero_div, sinc_zero]
    ring
  · have hs := sep_ne_zero
    have hx : a * sep / 2 ≠ 0 := div_ne_zero (mul_ne_zero ha hs) two_ne_zero
    have hcos : cos (a * sep) = 1 - 2 * sin (a * sep / 2) ^ 2 := by
      have h := cos_two_mul (a * sep / 2)
      rw [show 2 * (a * sep / 2) = a * sep by ring, cos_sq'] at h
      rw [h]
      ring
    rw [integral_tri_cos_of_ne ha, sinc_of_ne_zero hx, hcos]
    field_simp
    ring
lemma integral_sin_sub (b : ℝ) :
    ∫ t in (0 : ℝ)..sep, sin (π * sep - b * t)
      = sep * sin (π * sep - b * sep / 2) * sinc (b * sep / 2) := by
  rcases eq_or_ne b 0 with rfl | hb
  · simp only [zero_mul, zero_div, sub_zero, sinc_zero, mul_one, intervalIntegral.integral_const,
      smul_eq_mul]
  · have hs := sep_ne_zero
    have hx : b * sep / 2 ≠ 0 := div_ne_zero (mul_ne_zero hb hs) two_ne_zero
    have hgen : ∀ X Y : ℝ, cos (X - Y) - cos (X + Y) = 2 * sin X * sin Y := by
      intro X Y
      rw [cos_sub, cos_add]
      ring
    have key : cos (π * sep - b * sep) - cos (π * sep)
        = 2 * sin (π * sep - b * sep / 2) * sin (b * sep / 2) := by
      have h := hgen (π * sep - b * sep / 2) (b * sep / 2)
      rw [show π * sep - b * sep / 2 - b * sep / 2 = π * sep - b * sep by ring,
        show π * sep - b * sep / 2 + b * sep / 2 = π * sep by ring] at h
      exact h
    rw [intervalIntegral.integral_comp_sub_mul (f := sin) hb, integral_sin, mul_zero, sub_zero,
      key, sinc_of_ne_zero hx, smul_eq_mul]
    field_simp
lemma integral_half1 (u : ℝ) :
    ∫ t in (0 : ℝ)..sep, (sep - t) * cos ((2 * π * u + π) * t)
      = sep ^ 2 / 2 * sincN (sep * (u + 1 / 2)) ^ 2 := by
  unfold sincN
  rw [integral_tri_cos, show (2 * π * u + π) * sep / 2 = π * (sep * (u + 1 / 2)) by ring]
lemma integral_half2 (u : ℝ) :
    ∫ t in (0 : ℝ)..sep, (sep - t) * cos ((2 * π * u - π) * t)
      = sep ^ 2 / 2 * sincN (sep * (u - 1 / 2)) ^ 2 := by
  unfold sincN
  rw [integral_tri_cos, show (2 * π * u - π) * sep / 2 = π * (sep * (u - 1 / 2)) by ring]
lemma integral_half3 (u : ℝ) :
    ∫ t in (0 : ℝ)..sep, sin (π * sep - (π - 2 * π * u) * t)
      = π * sep ^ 2 * (u + 1 / 2) * sincN (sep * (u + 1 / 2)) * sincN (sep * (u - 1 / 2)) := by
  unfold sincN
  rw [integral_sin_sub,
    show π * sep - (π - 2 * π * u) * sep / 2 = π * (sep * (u + 1 / 2)) by ring,
    show (π - 2 * π * u) * sep / 2 = -(π * (sep * (u - 1 / 2))) by ring, sinc_neg,
    sin_eq_mul_sinc]
  ring
lemma integral_half4 (u : ℝ) :
    ∫ t in (0 : ℝ)..sep, sin (π * sep - (π + 2 * π * u) * t)
      = -(π * sep ^ 2 * (u - 1 / 2) * sincN (sep * (u + 1 / 2)) * sincN (sep * (u - 1 / 2))) := by
  unfold sincN
  rw [integral_sin_sub,
    show π * sep - (π + 2 * π * u) * sep / 2 = -(π * (sep * (u - 1 / 2))) by ring,
    show (π + 2 * π * u) * sep / 2 = π * (sep * (u + 1 / 2)) by ring, sin_neg,
    sin_eq_mul_sinc]
  ring
noncomputable def FMaj (t : ℝ) : ℝ :=
  2 * gammaM / sep ^ 2 * (max (sep - |t|) 0 * cos (π * t) + sin (π * max (sep - |t|) 0) / π)
lemma FMaj_neg (t : ℝ) : FMaj (-t) = FMaj t := by
  unfold FMaj
  rw [abs_neg, mul_neg, cos_neg]
lemma FMaj_eq_zero {t : ℝ} (ht : sep ≤ |t|) : FMaj t = 0 := by
  unfold FMaj
  rw [max_eq_right (by linarith : sep - |t| ≤ 0)]
  simp
lemma FMaj_of_mem {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ sep) :
    FMaj t = 2 * gammaM / sep ^ 2 * ((sep - t) * cos (π * t) + sin (π * (sep - t)) / π) := by
  unfold FMaj
  rw [abs_of_nonneg h0, max_eq_left (by linarith : (0 : ℝ) ≤ sep - t)]
lemma FMaj_zero : FMaj 0 = LMaj := by
  have hs := sep_ne_zero
  have hp := pi_ne_zero
  have hx : π * sep ≠ 0 := mul_ne_zero hp hs
  unfold FMaj LMaj sincN
  rw [abs_zero, sub_zero, max_eq_left sep_pos.le, mul_zero, cos_zero, sinc_of_ne_zero hx]
  field_simp
lemma continuous_FMaj : Continuous FMaj := by
  have hm : Continuous fun t : ℝ => max (sep - |t|) 0 :=
    (continuous_const.sub continuous_abs).max continuous_const
  have h : Continuous fun t : ℝ => 2 * gammaM / sep ^ 2
      * (max (sep - |t|) 0 * cos (π * t) + sin (π * max (sep - |t|) 0) / π) :=
    continuous_const.mul ((hm.mul (by fun_prop)).add
      ((continuous_sin.comp (continuous_const.mul hm)).div_const π))
  exact h
lemma hasCompactSupport_FMaj : HasCompactSupport FMaj :=
  HasCompactSupport.intro (isCompact_Icc (a := -sep) (b := sep)) fun t ht => by
    apply FMaj_eq_zero
    by_contra hcon
    have h := abs_lt.mp (not_le.mp hcon)
    exact ht ⟨h.1.le, h.2.le⟩
lemma integrable_FMaj_mul_cos (u : ℝ) :
    Integrable fun t : ℝ => FMaj t * cos (2 * π * u * t) :=
  (continuous_FMaj.mul (by fun_prop)).integrable_of_hasCompactSupport
    hasCompactSupport_FMaj.mul_right
lemma integrable_FMaj_mul_sin (u : ℝ) :
    Integrable fun t : ℝ => FMaj t * sin (2 * π * u * t) :=
  (continuous_FMaj.mul (by fun_prop)).integrable_of_hasCompactSupport
    hasCompactSupport_FMaj.mul_right
lemma integral_FMaj_cos_half (u : ℝ) :
    ∫ t in (0 : ℝ)..sep, FMaj t * cos (2 * π * u * t) = gMaj u / 2 := by
  have hs := sep_ne_zero
  have hp := pi_ne_zero
  have hcongr : ∀ t ∈ Set.uIcc (0 : ℝ) sep, FMaj t * cos (2 * π * u * t) =
      gammaM / sep ^ 2 * ((sep - t) * cos ((2 * π * u + π) * t))
      + gammaM / sep ^ 2 * ((sep - t) * cos ((2 * π * u - π) * t))
      + gammaM / (sep ^ 2 * π) * sin (π * sep - (π - 2 * π * u) * t)
      + gammaM / (sep ^ 2 * π) * sin (π * sep - (π + 2 * π * u) * t) := by
    intro t ht
    rw [Set.uIcc_of_le sep_pos.le] at ht
    rw [FMaj_of_mem ht.1 ht.2]
    have c1 : cos ((2 * π * u + π) * t)
        = cos (2 * π * u * t) * cos (π * t) - sin (2 * π * u * t) * sin (π * t) := by
      rw [add_mul, cos_add]
    have c2 : cos ((2 * π * u - π) * t)
        = cos (2 * π * u * t) * cos (π * t) + sin (2 * π * u * t) * sin (π * t) := by
      rw [sub_mul, cos_sub]
    have s1 : sin (π * sep - (π - 2 * π * u) * t)
        = sin (π * (sep - t)) * cos (2 * π * u * t)
          + cos (π * (sep - t)) * sin (2 * π * u * t) := by
      rw [show π * sep - (π - 2 * π * u) * t = π * (sep - t) + 2 * π * u * t by ring, sin_add]
    have s2 : sin (π * sep - (π + 2 * π * u) * t)
        = sin (π * (sep - t)) * cos (2 * π * u * t)
          - cos (π * (sep - t)) * sin (2 * π * u * t) := by
      rw [show π * sep - (π + 2 * π * u) * t = π * (sep - t) - 2 * π * u * t by ring, sin_sub]
    rw [c1, c2, s1, s2]
    field_simp
    ring
  rw [intervalIntegral.integral_congr hcongr]
  rw [intervalIntegral.integral_add, intervalIntegral.integral_add, intervalIntegral.integral_add,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_half1 u, integral_half2 u, integral_half3 u, integral_half4 u]
  · unfold gMaj
    field_simp
    ring
  all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _
theorem integral_FMaj_mul_cos (u : ℝ) : ∫ t, FMaj t * cos (2 * π * u * t) = gMaj u := by
  have hsupp : Function.support (fun t : ℝ => FMaj t * cos (2 * π * u * t))
      ⊆ Set.Ioc (-sep) sep := by
    intro t ht
    rw [Function.mem_support] at ht
    have hF : FMaj t ≠ 0 := left_ne_zero_of_mul ht
    have hlt : |t| < sep := by
      by_contra hcon
      exact hF (FMaj_eq_zero (not_lt.mp hcon))
    exact ⟨(abs_lt.mp hlt).1, (abs_lt.mp hlt).2.le⟩
  have hcont : Continuous fun t : ℝ => FMaj t * cos (2 * π * u * t) :=
    continuous_FMaj.mul (by fun_prop)
  have hneg : ∫ t in (-sep)..0, FMaj t * cos (2 * π * u * t)
      = ∫ t in (0 : ℝ)..sep, FMaj t * cos (2 * π * u * t) := by
    have h := intervalIntegral.integral_comp_neg (a := 0) (b := sep)
      (f := fun t : ℝ => FMaj t * cos (2 * π * u * t))
    rw [neg_zero] at h
    rw [← h]
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [FMaj_neg, mul_neg, cos_neg]
  rw [← intervalIntegral.integral_eq_integral_of_support_subset hsupp,
    ← intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable (-sep) 0)
      (hcont.intervalIntegrable 0 sep), hneg, integral_FMaj_cos_half]
  ring
lemma integral_FMaj_mul_sin (u : ℝ) : ∫ t, FMaj t * sin (2 * π * u * t) = 0 := by
  have h := integral_neg_eq_self (fun t : ℝ => FMaj t * sin (2 * π * u * t)) volume
  simp only [FMaj_neg, mul_neg, sin_neg, integral_neg] at h
  linarith
noncomputable def FMajC (t : ℝ) : ℂ := (FMaj t : ℂ)
lemma continuous_FMajC : Continuous FMajC :=
  Complex.continuous_ofReal.comp continuous_FMaj
lemma integrable_FMajC : Integrable FMajC :=
  (continuous_FMaj.integrable_of_hasCompactSupport hasCompactSupport_FMaj).ofReal
theorem fourier_FMajC (u : ℝ) : 𝓕 FMajC u = ((gMaj u : ℝ) : ℂ) := by
  have hc := integrable_FMaj_mul_cos u
  have hs := integrable_FMaj_mul_sin u
  have hpt : ∀ t : ℝ, Complex.exp (((-2 * π * t * u : ℝ) : ℂ) * Complex.I) • FMajC t
      = ((FMaj t * cos (2 * π * u * t) : ℝ) : ℂ)
        - ((FMaj t * sin (2 * π * u * t) : ℝ) : ℂ) * Complex.I := by
    intro t
    rw [smul_eq_mul, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      show -2 * π * t * u = -(2 * π * u * t) by ring, cos_neg, sin_neg]
    unfold FMajC
    push_cast
    ring
  rw [Real.fourier_real_eq_integral_exp_smul]
  simp_rw [hpt]
  rw [integral_sub hc.ofReal (hs.ofReal.mul_const _), integral_mul_const,
    integral_complex_ofReal, integral_complex_ofReal, integral_FMaj_mul_sin,
    integral_FMaj_mul_cos]
  simp
theorem integral_gMaj_mul_cos (t : ℝ) : ∫ u, gMaj u * cos (2 * π * t * u) = FMaj t := by
  have hF : 𝓕 FMajC = fun u : ℝ => ((gMaj u : ℝ) : ℂ) := funext fourier_FMajC
  have hinv : 𝓕⁻ (𝓕 FMajC) t = FMajC t :=
    MeasureTheory.Integrable.fourierInv_fourier_eq integrable_FMajC
      (by rw [hF]; exact integrable_gMaj.ofReal) continuous_FMajC.continuousAt
  rw [hF, Real.fourierInv_eq'] at hinv
  have hc := integrable_gMaj_mul_cos t
  have hs := integrable_gMaj_mul_sin t
  have hpt : ∀ v : ℝ, Complex.exp (((2 * π * inner ℝ v t : ℝ) : ℂ) * Complex.I)
        • ((gMaj v : ℝ) : ℂ)
      = ((gMaj v * cos (2 * π * t * v) : ℝ) : ℂ)
        + ((gMaj v * sin (2 * π * t * v) : ℝ) : ℂ) * Complex.I := by
    intro v
    have hin : inner ℝ v t = t * v := by simp
    rw [hin, smul_eq_mul, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      show 2 * π * (t * v) = 2 * π * t * v by ring]
    push_cast
    ring
  simp_rw [hpt] at hinv
  rw [integral_add hc.ofReal (hs.ofReal.mul_const _), integral_mul_const,
    integral_complex_ofReal, integral_complex_ofReal] at hinv
  have hre := congrArg Complex.re hinv
  rw [Complex.add_re, Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im, neg_zero,
    add_zero] at hre
  exact hre.trans (Complex.ofReal_re _)
end Pantera.Majorant
namespace Pantera
open Majorant
theorem integral_gMaj_cos (t : ℝ) (ht : sep ≤ |t|) :
    ∫ u, gMaj u * cos (2 * π * t * u) = 0 := by
  rw [integral_gMaj_mul_cos, FMaj_eq_zero ht]
end Pantera
end
section
open Real MeasureTheory
open scoped BigOperators
namespace Pantera
open Majorant
theorem lMajBound : LMajBound := by
  unfold LMajBound LMaj sincN
  have hpos : 0 < π * sep := mul_pos pi_pos sep_pos
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = π * (3 / 20) := ⟨_, rfl⟩
  have hy0 : 0 ≤ y := by rw [hy]; positivity
  have hylo : (4712388 : ℝ) / 10000000 ≤ y := by
    rw [hy]
    have h := pi_gt_d6
    norm_num at h
    linarith
  have hyhi : y ≤ (47123895 : ℝ) / 100000000 := by
    rw [hy]
    have h := pi_lt_d6
    norm_num at h
    linarith
  have h2 : (22206 : ℝ) / 100000 ≤ y ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hylo) (sub_nonneg.mpr hylo)]
  have h2' : y ^ 2 ≤ (22207 : ℝ) / 100000 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hyhi) hy0]
  have h4 : y ^ 4 ≤ (4932 : ℝ) / 100000 := by
    have e : y ^ 4 = y ^ 2 * y ^ 2 := by ring
    rw [e]
    nlinarith [mul_nonneg (sub_nonneg.mpr h2') (sq_nonneg y)]
  have hsin : sin (π * sep) = sin y := by
    rw [hy, ← sin_pi_sub]
    congr 1
    unfold sep
    ring
  have hpoly : Meshuggah.Majorant.sinPoly y (0 + 1 + 1 + 1)
      = y * (1 - y ^ 2 / 6 + y ^ 4 / 120) := by
    rw [Meshuggah.Majorant.sinPoly_succ, Meshuggah.Majorant.sinPoly_succ,
      Meshuggah.Majorant.sinPoly_succ, Meshuggah.Majorant.sinPoly_zero]
    norm_num [Nat.factorial]
    ring
  have hup : sin y ≤ Meshuggah.Majorant.sinPoly y (2 * 1 + 1) :=
    Meshuggah.Majorant.sin_le_sinPoly hy0 1
  have hQ : 1 - y ^ 2 / 6 + y ^ 4 / 120 ≤ (963401 : ℝ) / 1000000 := by linarith
  have key : sin (π * sep) ≤ y * ((963401 : ℝ) / 1000000) := by
    rw [hsin]
    exact hup.trans ((le_of_eq hpoly).trans (mul_le_mul_of_nonneg_left hQ hy0))
  have hr : sin (π * sep) / (π * sep) ≤ 3 / 17 * ((963401 : ℝ) / 1000000) := by
    rw [div_le_iff₀ hpos]
    refine key.trans (le_of_eq ?_)
    rw [hy]
    unfold sep
    ring
  rw [sinc_of_ne_zero hpos.ne']
  have hc : 2 * gammaM / sep = 26 / 17 := by
    unfold gammaM sep
    norm_num
  rw [hc]
  linarith
end Pantera
namespace Pantera.Majorant
noncomputable def quadForm {ι : Type} [Fintype ι] (y x : ι → ℝ) (u : ℝ) : ℝ :=
  ∑ i, ∑ j, x i * x j * cos (2 * π * (y i - y j) * u)
lemma quadForm_eq {ι : Type} [Fintype ι] (y x : ι → ℝ) (u : ℝ) :
    quadForm y x u = (∑ i, x i * cos (2 * π * y i * u)) ^ 2
      + (∑ i, x i * sin (2 * π * y i * u)) ^ 2 := by
  unfold quadForm
  rw [pow_two, pow_two, Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show 2 * π * (y i - y j) * u = 2 * π * y i * u - 2 * π * y j * u by ring, cos_sub]
  ring
lemma quadForm_nonneg {ι : Type} [Fintype ι] (y x : ι → ℝ) (u : ℝ) : 0 ≤ quadForm y x u := by
  rw [quadForm_eq]
  positivity
lemma continuous_quadForm {ι : Type} [Fintype ι] (y x : ι → ℝ) : Continuous (quadForm y x) := by
  have h : Continuous fun u : ℝ => ∑ i, ∑ j, x i * x j * cos (2 * π * (y i - y j) * u) :=
    continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => by fun_prop
  exact h
lemma integrable_gMaj_mul_term (a c : ℝ) :
    Integrable fun u : ℝ => gMaj u * (c * cos (2 * π * a * u)) := by
  have h := (integrable_gMaj_mul_cos a).const_mul c
  have e : (fun u : ℝ => gMaj u * (c * cos (2 * π * a * u)))
      = fun u : ℝ => c * (gMaj u * cos (2 * π * a * u)) := by
    funext u; ring
  rw [e]
  exact h
lemma quadForm_expand {ι : Type} [Fintype ι] (y x : ι → ℝ) :
    (fun u : ℝ => gMaj u * quadForm y x u)
      = fun u : ℝ => ∑ i, ∑ j, gMaj u * (x i * x j * cos (2 * π * (y i - y j) * u)) := by
  funext u
  simp only [quadForm, Finset.mul_sum]
lemma integrable_gMaj_mul_quadForm {ι : Type} [Fintype ι] (y x : ι → ℝ) :
    Integrable fun u : ℝ => gMaj u * quadForm y x u := by
  rw [quadForm_expand]
  exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    integrable_gMaj_mul_term (y i - y j) (x i * x j)
theorem integral_gMaj_mul_quadForm {ι : Type} [Fintype ι] (y x : ι → ℝ)
    (hsep : ∀ i j, i ≠ j → sep ≤ |y i - y j|) :
    ∫ u, gMaj u * quadForm y x u = LMaj * ∑ i, x i ^ 2 := by
  classical
  have hval : ∀ i j, ∫ u, gMaj u * (x i * x j * cos (2 * π * (y i - y j) * u))
      = if i = j then LMaj * x i ^ 2 else 0 := by
    intro i j
    have e : (fun u : ℝ => gMaj u * (x i * x j * cos (2 * π * (y i - y j) * u)))
        = fun u : ℝ => x i * x j * (gMaj u * cos (2 * π * (y i - y j) * u)) := by
      funext u; ring
    rw [e, integral_const_mul]
    split_ifs with hij
    · subst hij
      rw [sub_self, integral_gMaj_mul_cos, FMaj_zero]
      ring
    · rw [integral_gMaj_cos _ (hsep i j hij), mul_zero]
  rw [quadForm_expand]
  calc ∫ u, ∑ i, ∑ j, gMaj u * (x i * x j * cos (2 * π * (y i - y j) * u))
      = ∑ i, ∫ u, ∑ j, gMaj u * (x i * x j * cos (2 * π * (y i - y j) * u)) :=
        integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
          integrable_gMaj_mul_term (y i - y j) (x i * x j)
    _ = ∑ i, ∑ j, ∫ u, gMaj u * (x i * x j * cos (2 * π * (y i - y j) * u)) :=
        Finset.sum_congr rfl fun i _ => integral_finsetSum _ fun j _ =>
          integrable_gMaj_mul_term (y i - y j) (x i * x j)
    _ = ∑ i, ∑ j, if i = j then LMaj * x i ^ 2 else 0 :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hval i j
    _ = ∑ i, LMaj * x i ^ 2 := Finset.sum_congr rfl fun i _ => by simp
    _ = LMaj * ∑ i, x i ^ 2 := (Finset.mul_sum _ _ _).symm
end Pantera.Majorant
namespace Pantera
open Majorant
theorem separatedBound : SeparatedBound := by
  intro ι _ y x w hsep hw hw0 hwg
  have hDnn := quadForm_nonneg y x
  have hgD := integrable_gMaj_mul_quadForm y x
  have hwD : Integrable fun u : ℝ => w u * quadForm y x u := by
    refine hgD.mono' (hw.mul (continuous_quadForm y x).measurable).aestronglyMeasurable
      (ae_of_all _ fun u => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hw0 u) (hDnn u))]
    exact mul_le_mul_of_nonneg_right (hwg u) (hDnn u)
  have h1 : ∫ u, w u * quadForm y x u ≤ ∫ u, gMaj u * quadForm y x u :=
    integral_mono hwD hgD fun u => mul_le_mul_of_nonneg_right (hwg u) (hDnn u)
  rw [integral_gMaj_mul_quadForm y x hsep] at h1
  exact h1
end Pantera
end
section
/-
Concrete majorant for Samuel Lavery's attempt-016 AM window.

The imported AM definitions/bounds retain their original Apache-2.0 and
transitive notices in Attempt016Base. The two-sinc Fourier identities and
Taylor inequalities below are reused from Simple673/Distinct839, with an
explicit changed amplitude 7/10. No old-profile domination is assumed.

Source-only draft: no compilation or kernel-acceptance claim.
-/
noncomputable section
open Real MeasureTheory
open scoped BigOperators
namespace Opeth.AMMajorant
def scaledMajorant (s : ℝ) : ℝ := (14 / 13) * Pantera.gMaj s
lemma rho_pos : 0 < AMW.rhoAM := by
  unfold AMW.rhoAM
  exact one_div_pos.mpr AMW.K0AM_pos
lemma rho_le : AMW.rhoAM ≤ (109 / 100 : ℝ) := by
  have h := AMW.G.rhoAM_bounds.2
  norm_num at h ⊢
  linarith
lemma pi_coarse : (157 / 50 : ℝ) ≤ π ∧ π ≤ 22 / 7 := by
  have h := AMW.G.pi_bounds15
  constructor <;> linarith [h.1, h.2]
lemma scaledMajorant_eq (s : ℝ) :
    scaledMajorant s = (7 / 10) *
      (sinc (π * (17 / 20) * (s - 1 / 2)) +
        sinc (π * (17 / 20) * (s + 1 / 2))) ^ 2 := by
  simp only [scaledMajorant, Pantera.gMaj, Pantera.gammaM,
    Pantera.sep, Meshuggah.sincN, mul_assoc]
  ring
lemma sinc_lower (z : ℝ) :
    1 - z ^ 2 / 6 + z ^ 4 / 120 - z ^ 6 / 5040 ≤ sinc z := by
  have h := Meshuggah.Majorant.sincPoly_le_sinc z 1
  norm_num [Meshuggah.Majorant.sincPoly] at h
  nlinarith only [h]
lemma cos_core_upper (s : ℝ) :
    cos (sqrt 2 * s) ≤ 1 - s ^ 2 + s ^ 4 / 6 := by
  have h2 : (sqrt 2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h4 : (sqrt 2 : ℝ) ^ 4 = 4 := by
    calc (sqrt 2 : ℝ) ^ 4 = ((sqrt 2) ^ 2) ^ 2 := by ring
      _ = 4 := by rw [h2]; norm_num
  calc cos (sqrt 2 * s) ≤ Meshuggah.Majorant.cosPoly (sqrt 2 * s) 3 :=
      Meshuggah.Majorant.cos_le_cosPoly (sqrt 2 * s) 1
    _ = 1 - s ^ 2 + s ^ 4 / 6 := by
      norm_num [Meshuggah.Majorant.cosPoly, mul_pow, h2, h4] <;> ring
lemma profile_upper {s : ℝ} (hs : |s| ≤ 1 / 2) :
    AMW.rhoAM * AMW.vAM s ≤
      (109 / 100) * (1082583774 / 1000000000 - s ^ 2 + s ^ 4 / 6) := by
  have hv0 : 0 ≤ AMW.vAM s := le_trans (by norm_num) (AMW.vAM_ge_core hs)
  have hv : AMW.vAM s ≤ 1082583774 / 1000000000 - s ^ 2 + s ^ 4 / 6 := by
    rw [AMW.vAM_eq]
    linarith [cos_core_upper s, (abs_le.mp (AMW.abs_pAM_le s)).2]
  exact (mul_le_mul_of_nonneg_right rho_le hv0).trans
    (mul_le_mul_of_nonneg_left hv (by norm_num))
/- (bridge-port 2026-10-20) near the window edge, `9/20 ≤ |s| ≤ 1/2`, `c_j cos(2πjs) = a_j cos(2πju)` with
`a_j = (-1)^j c_j`, `u = 1/2 - |s|`, and `a cos y ≤ a + max 0 (-a) · y²/2`: a signed bound on `pAM` in place of
`∑ |c_j|`, so the window condition at `s = 1/2` is on `∑ (-1)^j c_j`. -/
lemma mul_cos_le (α y : ℝ) : α * cos y ≤ α + max 0 (-α) * (y ^ 2 / 2) := by
  rcases le_or_gt 0 α with h | h
  · have hc := Real.cos_le_one y
    have hm : 0 ≤ max 0 (-α) * (y ^ 2 / 2) := mul_nonneg (le_max_left _ _) (by positivity)
    nlinarith
  · have hc := Real.one_sub_sq_div_two_le_cos (x := y)
    rw [max_eq_right (by linarith)]
    nlinarith
lemma cos_reflect (k : ℕ) (a : ℝ) :
    cos (2 * π * k * a) = (-1) ^ k * cos (2 * π * k * (1 / 2 - a)) := by
  rw [show 2 * π * k * a = k * π - 2 * π * k * (1 / 2 - a) by ring, Real.cos_nat_mul_pi_sub]
lemma pAM_le_edge {s : ℝ} (hs1 : 9 / 20 ≤ |s|) (hs2 : |s| ≤ 1 / 2) :
    AMW.pAM s ≤ 21590879 / 1000000000 := by
  have hpi := Real.pi_lt_d4
  have hpi0 := Real.pi_pos
  set u : ℝ := 1 / 2 - |s| with hu
  have hu0 : 0 ≤ u := by linarith
  have hu1 : u ≤ 1 / 20 := by linarith
  have hterm : ∀ j ∈ Finset.range 16, (AMW.cAM (j + 1) : ℝ) * cos (AMW.ωAM (j + 1) * s)
      ≤ (-1) ^ (j + 1) * (AMW.cAM (j + 1) : ℝ)
        + max 0 (-((-1) ^ (j + 1) * (AMW.cAM (j + 1) : ℝ))) * (2 * 3.1416 ^ 2 * ((j : ℝ) + 1) ^ 2 / 400) := by
    intro j _
    have hj : (0 : ℝ) ≤ (j : ℝ) + 1 := by positivity
    have e : cos (AMW.ωAM (j + 1) * s) = (-1) ^ (j + 1) * cos (2 * π * ((j + 1 : ℕ) : ℝ) * u) := by
      rw [AMW.ωAM_succ, ← Real.cos_abs, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * π * ((j : ℝ) + 1)),
        show 2 * π * ((j : ℝ) + 1) * |s| = 2 * π * ((j + 1 : ℕ) : ℝ) * |s| by push_cast; ring, cos_reflect]
    rw [e, ← mul_assoc, mul_comm (AMW.cAM (j + 1) : ℝ)]
    refine (mul_cos_le _ _).trans ?_
    have hy : (2 * π * ((j + 1 : ℕ) : ℝ) * u) ^ 2 / 2 = 2 * π ^ 2 * ((j : ℝ) + 1) ^ 2 * u ^ 2 := by
      push_cast; ring
    have hp2 : π ^ 2 ≤ 3.1416 ^ 2 := pow_le_pow_left₀ hpi0.le hpi.le 2
    have hu2 : u ^ 2 ≤ 1 / 400 := by nlinarith
    have hj2 : 0 ≤ ((j : ℝ) + 1) ^ 2 := sq_nonneg _
    have hyb : (2 * π * ((j + 1 : ℕ) : ℝ) * u) ^ 2 / 2 ≤ 2 * 3.1416 ^ 2 * ((j : ℝ) + 1) ^ 2 / 400 := by
      rw [hy]
      have h1 : π ^ 2 * u ^ 2 ≤ 3.1416 ^ 2 * (1 / 400) :=
        mul_le_mul hp2 hu2 (sq_nonneg _) (by positivity)
      nlinarith [mul_le_mul_of_nonneg_left h1 hj2]
    linarith [mul_le_mul_of_nonneg_left hyb (le_max_left 0 (-((-1) ^ (j + 1) * (AMW.cAM (j + 1) : ℝ))))]
  refine (Finset.sum_le_sum hterm).trans ?_
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, AMW.cAM, AMW.cAMn]
  norm_num [max_def]
lemma profile_upper_edge {s : ℝ} (hs : |s| ≤ 1 / 2) (hs1 : 9 / 20 ≤ |s|) :
    AMW.rhoAM * AMW.vAM s ≤
      (109 / 100) * (1021590879 / 1000000000 - s ^ 2 + s ^ 4 / 6) := by
  have hv0 : 0 ≤ AMW.vAM s := le_trans (by norm_num) (AMW.vAM_ge_core hs)
  have hv : AMW.vAM s ≤ 1021590879 / 1000000000 - s ^ 2 + s ^ 4 / 6 := by
    rw [AMW.vAM_eq]
    linarith [cos_core_upper s, pAM_le_edge hs1 hs]
  exact (mul_le_mul_of_nonneg_right rho_le hv0).trans
    (mul_le_mul_of_nonneg_left hv (by norm_num))
private lemma frequency_powers :
    (π * (17 / 20) : ℝ) ^ 2 ≤ 357 / 50 ∧
    31684 / 625 ≤ (π * (17 / 20) : ℝ) ^ 4 ∧
    (π * (17 / 20) : ℝ) ^ 6 ≤ 364 := by
  set d : ℝ := π * (17 / 20)
  have hd0 : 0 ≤ d := by dsimp [d]; positivity
  have hlo : (2669 / 1000 : ℝ) ≤ d := by
    dsimp [d]; linarith [pi_coarse.1]
  have hhi : d ≤ (187 / 70 : ℝ) := by
    dsimp [d]; linarith [pi_coarse.2]
  have h2lo : (178 / 25 : ℝ) ≤ d ^ 2 := by
    have h := mul_nonneg (sub_nonneg.mpr hlo)
      (show 0 ≤ d + 2669 / 1000 by positivity)
    nlinarith only [h]
  have h2hi : d ^ 2 ≤ (357 / 50 : ℝ) := by
    have h := mul_nonneg (sub_nonneg.mpr hhi)
      (show 0 ≤ 187 / 70 + d by positivity)
    nlinarith only [h]
  have h4lo : (31684 / 625 : ℝ) ≤ d ^ 4 := by
    have h := mul_nonneg (sub_nonneg.mpr h2lo)
      (show 0 ≤ d ^ 2 + 178 / 25 by positivity)
    nlinarith only [h]
  have h6hi : d ^ 6 ≤ (364 : ℝ) := by
    have h := mul_nonneg (sub_nonneg.mpr h2hi)
      (show 0 ≤ (357 / 50 : ℝ) ^ 2 + (357 / 50) * d ^ 2 + (d ^ 2) ^ 2 by
        positivity)
    nlinarith only [h]
  exact ⟨h2hi, h4lo, h6hi⟩
lemma sinc_sum_lower {s : ℝ} (hs : |s| ≤ 1 / 2) :
    29 / 20 - (5 / 4) * s ^ 2 ≤
      sinc (π * (17 / 20) * (s - 1 / 2)) +
        sinc (π * (17 / 20) * (s + 1 / 2)) := by
  set d : ℝ := π * (17 / 20)
  set x : ℝ := s ^ 2
  have hx0 : 0 ≤ x := sq_nonneg s
  have hx1 : x ≤ 1 / 4 := by
    have h := abs_le.mp hs
    dsimp [x]
    nlinarith [h.1, h.2]
  have hd := frequency_powers
  change d ^ 2 ≤ 357 / 50 ∧ 31684 / 625 ≤ d ^ 4 ∧ d ^ 6 ≤ 364 at hd
  have hT :
      2 - d ^ 2 / 6 * (1 / 2 + 2 * x) +
          d ^ 4 / 120 * (1 / 8 + 3 * x + 2 * x ^ 2) -
          d ^ 6 / 5040 * (1 / 32 + (15 / 8) * x + (15 / 2) * x ^ 2 + 2 * x ^ 3)
        ≤ sinc (d * (s - 1 / 2)) + sinc (d * (s + 1 / 2)) := by
    calc
      _ = (1 - (d * (s - 1 / 2)) ^ 2 / 6 + (d * (s - 1 / 2)) ^ 4 / 120 -
              (d * (s - 1 / 2)) ^ 6 / 5040) +
          (1 - (d * (s + 1 / 2)) ^ 2 / 6 + (d * (s + 1 / 2)) ^ 4 / 120 -
              (d * (s + 1 / 2)) ^ 6 / 5040) := by dsimp [x]; ring
      _ ≤ _ := add_le_add (sinc_lower _) (sinc_lower _)
  have hm2 := mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right hd.1 (show (0 : ℝ) ≤ 6 by norm_num))
    (show 0 ≤ 1 / 2 + 2 * x by positivity)
  have hm4 := mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right hd.2.1 (show (0 : ℝ) ≤ 120 by norm_num))
    (show 0 ≤ 1 / 8 + 3 * x + 2 * x ^ 2 by positivity)
  have hm6 := mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right hd.2.2 (show (0 : ℝ) ≤ 5040 by norm_num))
    (show 0 ≤ 1 / 32 + (15 / 8) * x + (15 / 2) * x ^ 2 + 2 * x ^ 3 by positivity)
  have hC :
      (2 - 119 / 200 + 7921 / 150000 - 13 / 5760) +
          (-119 / 50 + 7921 / 6250 - 13 / 96) * x +
          (31684 / 37500 - 13 / 24) * x ^ 2 - (13 / 90) * x ^ 3
        ≤ sinc (d * (s - 1 / 2)) + sinc (d * (s + 1 / 2)) := by
    nlinarith only [hT, hm2, hm4, hm6]
  have hlast : 0 ≤ (31684 / 37500 - 13 / 24 : ℝ) - (13 / 90) * x := by
    linarith only [hx1]
  have hprod := mul_nonneg (sq_nonneg x) hlast
  change 29 / 20 - (5 / 4) * x ≤ _
  nlinarith only [hC, hx0, hprod]
theorem normalized_profile_margin {s : ℝ} (hs : |s| ≤ 1 / 2) :
    AMW.rhoAM * AMW.vAM s + 1 / 1000 ≤ scaledMajorant s := by
  set x : ℝ := s ^ 2
  set S : ℝ := sinc (π * (17 / 20) * (s - 1 / 2)) +
    sinc (π * (17 / 20) * (s + 1 / 2))
  have hx0 : 0 ≤ x := sq_nonneg s
  have hx1 : x ≤ 1 / 4 := by
    have h := abs_le.mp hs
    dsimp [x]
    nlinarith [h.1, h.2]
  have hS : 29 / 20 - (5 / 4) * x ≤ S := sinc_sum_lower hs
  have hp : 0 ≤ 29 / 20 - (5 / 4) * x := by linarith
  have hS0 : 0 ≤ S := hp.trans hS
  have hsquare := mul_nonneg (sub_nonneg.mpr hS)
    (add_nonneg hS0 hp)
  have h4 : s ^ 4 = x ^ 2 := by dsimp [x]; ring
  rw [scaledMajorant_eq]
  change AMW.rhoAM * AMW.vAM s + 1 / 1000 ≤ (7 / 10) * S ^ 2
  rcases le_or_gt |s| (9 / 20) with hA | hB
  · have hxA : x ≤ 81 / 400 := by
      have h := abs_le.mp hA
      dsimp [x]
      nlinarith [h.1, h.2]
    have hq := mul_nonneg (sub_nonneg.mpr hxA)
      (show 0 ≤ (579 / 400 : ℝ) - (2189 / 2400) * (x + 81 / 400) by linarith)
    have hv := profile_upper hs
    rw [h4] at hv
    change AMW.rhoAM * AMW.vAM s ≤ (109 / 100) * (1082583774 / 1000000000 - x + x ^ 2 / 6) at hv
    nlinarith only [hv, hsquare, hq]
  · have hq := mul_nonneg (sub_nonneg.mpr hx1)
      (show 0 ≤ (579 / 400 : ℝ) - (2189 / 2400) * (x + 1 / 4) by linarith)
    have hv := profile_upper_edge hs hB.le
    rw [h4] at hv
    change AMW.rhoAM * AMW.vAM s ≤ (109 / 100) * (1021590879 / 1000000000 - x + x ^ 2 / 6) at hv
    nlinarith only [hv, hsquare, hq]
theorem normalized_profile_le_scaled_majorant {s : ℝ} (hs : |s| ≤ 1 / 2) :
    AMW.rhoAM * AMW.vAM s ≤ scaledMajorant s := by
  linarith [normalized_profile_margin hs]
end Opeth.AMMajorant
end
section
/-
Actual finite-height separated Gram bound for the attempt-016 AM window.

Copyright (c) 2026 R. Arun Chandru. Apache-2.0.
The AM objects and their proofs retain Samuel Lavery's Apache-2.0 and
transitive notices in Attempt016Base. Generic Poisson/sum-of-squares
manipulations are adapted from Kristian Muri Knausgard's Apache-2.0
Distinct839/ZeroKernel/{Window,Separated}.lean. This module changes the realized
window, domination, and normalization explicitly to the actual AM family.


new analytic hypothesis, numerical oracle, or original Simple673 local
inequality is used. The whole finite-height matrix is bounded directly.
-/
noncomputable section
open Real Filter Topology MeasureTheory Zeta23
open scoped BigOperators
namespace Opeth.AMSeparatedGram
private lemma re_paperFT_ofReal {g : ℝ → ℝ} (hg : Continuous g)
    (hs : HasCompactSupport g) (r : ℝ) :
    (paperFT (fun u => (g u : ℂ)) r).re = ∫ u, g u * cos (r * u) := by
  have hint : Integrable (fun u : ℝ =>
      (g u : ℂ) * Complex.exp (Complex.I * (r : ℂ) * (u : ℂ))) := by
    refine Continuous.integrable_of_hasCompactSupport ?_ ?_
    · exact (Complex.continuous_ofReal.comp hg).mul
        (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
    · refine hs.mono fun u hu => ?_
      rw [Function.mem_support] at hu ⊢
      intro h0
      apply hu
      rw [h0, Complex.ofReal_zero, zero_mul]
  have h := Complex.reCLM.integral_comp_comm hint
  simp only [Complex.reCLM_apply] at h
  rw [paperFT_def, ← h]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  have e : Complex.I * (r : ℂ) * (u : ℂ) = ((r * u : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  show ((g u : ℂ) * Complex.exp (Complex.I * (r : ℂ) * (u : ℂ))).re =
    g u * cos (r * u)
  rw [e, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
private lemma VPhiR_eq_integral {v : ℝ → ℝ} {L w c : ℝ}
    (hW : AdmWindow v L w c) (r : ℝ) :
    AdmWindow.VPhiR v r = ∫ u, v u ^ 2 * cos (r * u) :=
  re_paperFT_ofReal hW.sq_continuous hW.sq_hasCompactSupport r
private lemma integrable_sq_mul_cos {v : ℝ → ℝ} {L w c : ℝ}
    (hW : AdmWindow v L w c) (r : ℝ) :
    Integrable (fun u => v u ^ 2 * cos (r * u)) := by
  refine Continuous.integrable_of_hasCompactSupport
    (hW.sq_continuous.mul (continuous_cos.comp (continuous_const.mul continuous_id))) ?_
  refine hW.sq_hasCompactSupport.mono fun u hu => ?_
  rw [Function.mem_support] at hu ⊢
  intro h0
  apply hu
  rw [h0, zero_mul]
private lemma finite_sum_le_hasSum {f : ℤ → ℝ} {S : ℝ} (d : ℕ)
    (hf : HasSum f S) (h0 : ∀ k, 0 ≤ f k) :
    ∑ k : Fin d, f ((k : ℕ) : ℤ) ≤ S := by
  classical
  have he : ∑ k : Fin d, f ((k : ℕ) : ℤ) =
      ∑ k ∈ (Finset.range d).map Nat.castEmbedding, f k := by
    rw [Finset.sum_map]
    exact Fin.sum_univ_eq_sum_range (fun n : ℕ => f (n : ℤ)) d
  rw [he]
  exact sum_le_hasSum _ (fun k _ => h0 k) hf
private lemma poisson_square {v : ℝ → ℝ} {L w c : ℝ}
    (hW : AdmWindow v L w c) (T : ℝ) {ι : Type} [Fintype ι]
    (γ z : ι → ℝ) :
    HasSum (fun k : ℤ =>
        (∑ i, z i * AdmWindow.vHatR v (γ i - (T + k * (2 * π / L)))) ^ 2)
      (L * ∑ i, ∑ j, z i * z j * AdmWindow.VPhiR v (γ i - γ j)) := by
  have h : HasSum (fun k : ℤ => ∑ i, ∑ j, z i * z j *
        (AdmWindow.vHatR v (γ i - (T + k * (2 * π / L))) *
          AdmWindow.vHatR v (γ j - (T + k * (2 * π / L)))))
      (∑ i, ∑ j, z i * z j * (L * AdmWindow.VPhiR v (γ i - γ j))) :=
    hasSum_sum fun i _ => hasSum_sum fun j _ =>
      (hW.hasSum_vHatR_mul T (γ i) (γ j)).mul_left (z i * z j)
  convert h using 1
  · funext k
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
private lemma cosine_integral {v : ℝ → ℝ} {L w c : ℝ}
    (hW : AdmWindow v L w c) {ι : Type} [Fintype ι] (γ z : ι → ℝ) :
    ∑ i, ∑ j, z i * z j * AdmWindow.VPhiR v (γ i - γ j) =
      ∫ u, v u ^ 2 * ∑ i, ∑ j, z i * z j * cos ((γ i - γ j) * u) := by
  have hint : ∀ i j,
      Integrable (fun u => z i * z j * (v u ^ 2 * cos ((γ i - γ j) * u))) :=
    fun i j => (integrable_sq_mul_cos hW (γ i - γ j)).const_mul _
  calc
    _ = ∑ i, ∑ j, ∫ u, z i * z j * (v u ^ 2 * cos ((γ i - γ j) * u)) := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [VPhiR_eq_integral hW, integral_const_mul]
    _ = ∫ u, ∑ i, ∑ j, z i * z j * (v u ^ 2 * cos ((γ i - γ j) * u)) := by
      rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint i j]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_finsetSum _ fun j _ => hint i j]
    _ = _ := by
      refine integral_congr_ae (ae_of_all _ fun u => ?_)
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring
private lemma change_scale (f : ℝ → ℝ) {L : ℝ} (hL : 0 < L) :
    ∫ u, f u = L * ∫ s, f (L * s) := by
  rw [Measure.integral_comp_mul_left f L, smul_eq_mul,
    abs_of_pos (inv_pos.mpr hL), ← mul_assoc, mul_inv_cancel₀ hL.ne', one_mul]
theorem scaled_separated_bound (ι : Type) [Fintype ι] (y z : ι → ℝ)
    (w : ℝ → ℝ) (hsep : ∀ i j, i ≠ j → 17 / 20 ≤ |y i - y j|)
    (hw : Measurable w) (hw0 : ∀ s, 0 ≤ w s)
    (hwM : ∀ s, w s ≤ AMMajorant.scaledMajorant s) :
    (∫ s, w s * ∑ i, ∑ j, z i * z j * cos (2 * π * (y i - y j) * s))
      ≤ (1253 / 650) * ∑ i, z i ^ 2 := by
  have hsmall : ∀ s, (13 / 14 : ℝ) * w s ≤ Pantera.gMaj s := by
    intro s
    have h := hwM s
    unfold AMMajorant.scaledMajorant at h
    linarith
  have hs : ∀ i j, i ≠ j → Pantera.sep ≤ |y i - y j| := by
    simpa only [Pantera.sep] using hsep
  have h := Pantera.separatedBound ι y z (fun s => (13 / 14) * w s) hs
    (measurable_const.mul hw) (fun s => mul_nonneg (by norm_num) (hw0 s)) hsmall
  have hscale :
      (∫ s, ((13 / 14 : ℝ) * w s) *
        ∑ i, ∑ j, z i * z j * cos (2 * π * (y i - y j) * s)) =
      (13 / 14 : ℝ) *
        ∫ s, w s * ∑ i, ∑ j, z i * z j * cos (2 * π * (y i - y j) * s) := by
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun s => by ring)
  rw [hscale] at h
  have hmass : Pantera.LMaj ≤ (179 / 100 : ℝ) := Pantera.lMajBound
  have hn : 0 ≤ ∑ i, z i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hm := mul_le_mul_of_nonneg_right hmass hn
  linarith
def realizedWeight (P : Params) (T s : ℝ) : ℝ :=
  AMW.rhoAM * AMW.MAM * AMW.WAM P T (P.L T * s) ^ 2
theorem realizedWeight_nonneg (P : Params) (T s : ℝ) :
    0 ≤ realizedWeight P T s :=
  mul_nonneg (mul_nonneg AMMajorant.rho_pos.le AMW.MAM_pos.le) (sq_nonneg _)
theorem realizedWeight_measurable {P : Params} (hP : P.Valid) (T : ℝ)
    (h8 : 8 * P.w ≤ P.L T) : Measurable (realizedWeight P T) := by
  have hW := AMW.admWindow_WAM hP T h8
  exact (continuous_const.mul
    ((hW.continuous.comp (continuous_const.mul continuous_id)).pow 2)).measurable
theorem realizedWeight_le {P : Params} (hP : P.Valid) (T : ℝ)
    (h8 : 8 * P.w ≤ P.L T) (s : ℝ) :
    realizedWeight P T s ≤ AMMajorant.scaledMajorant s := by
  have hW := AMW.admWindow_WAM hP T h8
  have hL := hW.L_pos
  have hw : 0 < P.w := by linarith [hP.one_le_w]
  by_cases hs : |s| ≤ 1 / 2
  · have hsq : AMW.WAM P T (P.L T * s) ^ 2 =
        (AMW.vAM s / AMW.MAM) * Taper.phi P.ϱ (P.L T) P.w (P.L T * s) ^ 2 := by
      rw [AMW.WAM, AMW.phiW_sq_eq hP.taper hw hL, AMW.hW,
        mul_div_cancel_left₀ s hL.ne']
    have ht0 : 0 ≤ Taper.phi P.ϱ (P.L T) P.w (P.L T * s) :=
      Taper.phi_nonneg hP.taper _
    have ht1 : Taper.phi P.ϱ (P.L T) P.w (P.L T * s) ≤ 1 :=
      Taper.phi_le_one hP.taper _
    have hv : 0 ≤ AMW.vAM s := (by norm_num : (0 : ℝ) ≤ 667 / 1000).trans
      (AMW.vAM_ge_core hs)
    have he : realizedWeight P T s = AMW.rhoAM * AMW.vAM s *
        Taper.phi P.ϱ (P.L T) P.w (P.L T * s) ^ 2 := by
      rw [realizedWeight, hsq]
      field_simp [AMW.MAM_pos.ne'] <;> ring
    rw [he]
    exact (mul_le_of_le_one_right (mul_nonneg AMMajorant.rho_pos.le hv)
      (pow_le_one₀ ht0 ht1)).trans (AMMajorant.normalized_profile_le_scaled_majorant hs)
  · have hfar : P.L T / 2 ≤ |P.L T * s| := by
      rw [abs_mul, abs_of_pos hL]
      have := lt_of_not_ge hs
      nlinarith
    have hzero := hW.support (P.L T * s) hfar
    rw [realizedWeight, hzero, zero_pow (by omega : 2 ≠ 0), mul_zero]
    exact mul_nonneg (by norm_num) (Pantera.gMaj_nonneg s)
def realKernel (P : Params) (T γ γ' : ℝ) : ℝ :=
  ((AMW.atAM P T).a T * P.L T ^ 2)⁻¹ *
    ∑ k : Fin (P.d T),
      AdmWindow.vHatR (AMW.WAM P T)
        (γ - (T + (((k : ℕ) : ℤ) : ℝ) * (2 * π / P.L T))) *
      AdmWindow.vHatR (AMW.WAM P T)
        (γ' - (T + (((k : ℕ) : ℤ) : ℝ) * (2 * π / P.L T)))
theorem realKernel_form_le {P : Params} (hP : P.Valid) (T : ℝ)
    (h8 : 8 * P.w ≤ P.L T) (ha : 0 < (AMW.atAM P T).a T)
    (ι : Type) [Fintype ι] (γ z : ι → ℝ)
    (hsep : ∀ i j, i ≠ j → 17 / 20 ≤
      |P.L T * (γ i - T) / (2 * π) - P.L T * (γ j - T) / (2 * π)|) :
    (∑ i, ∑ j, z i * realKernel P T (γ i) (γ j) * z j) ≤
      (AMW.rhoAM * AMW.MAM * (AMW.atAM P T).a T)⁻¹ *
        (1253 / 650) * ∑ i, z i ^ 2 := by
  have hW := AMW.admWindow_WAM hP T h8
  set L := P.L T with hLdef
  set a := (AMW.atAM P T).a T with hadef
  have hL : 0 < L := hW.L_pos
  have hc : 0 < a * L ^ 2 := by positivity
  set F : ι → ℤ → ℝ := fun i k =>
    AdmWindow.vHatR (AMW.WAM P T) (γ i - (T + k * (2 * π / L))) with hFdef
  set y : ι → ℝ := fun i => L * (γ i - T) / (2 * π) with hydef
  have hA : (∑ i, ∑ j, z i * realKernel P T (γ i) (γ j) * z j) =
      (a * L ^ 2)⁻¹ * ∑ k : Fin (P.d T), (∑ i, z i * F i ((k : ℕ) : ℤ)) ^ 2 := by
    have hpt : ∀ i j, z i * realKernel P T (γ i) (γ j) * z j =
        ∑ k : Fin (P.d T), (a * L ^ 2)⁻¹ *
          ((z i * F i ((k : ℕ) : ℤ)) * (z j * F j ((k : ℕ) : ℤ))) := by
      intro i j
      simp only [realKernel, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      dsimp [F, a, L]
      push_cast
      ring
    rw [Finset.mul_sum]
    calc
      _ = ∑ i, ∑ j, ∑ k : Fin (P.d T), (a * L ^ 2)⁻¹ *
          ((z i * F i ((k : ℕ) : ℤ)) * (z j * F j ((k : ℕ) : ℤ))) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hpt i j
      _ = ∑ i, ∑ k : Fin (P.d T), ∑ j, (a * L ^ 2)⁻¹ *
          ((z i * F i ((k : ℕ) : ℤ)) * (z j * F j ((k : ℕ) : ℤ))) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ k : Fin (P.d T), ∑ i, ∑ j, (a * L ^ 2)⁻¹ *
          ((z i * F i ((k : ℕ) : ℤ)) * (z j * F j ((k : ℕ) : ℤ))) :=
        Finset.sum_comm
      _ = _ := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [sq (∑ i, z i * F i ((k : ℕ) : ℤ)), Finset.sum_mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
  have hB : (∑ k : Fin (P.d T), (∑ i, z i * F i ((k : ℕ) : ℤ)) ^ 2) ≤
      L * ∑ i, ∑ j, z i * z j * AdmWindow.VPhiR (AMW.WAM P T) (γ i - γ j) :=
    finite_sum_le_hasSum (P.d T) (poisson_square hW T γ z) (fun k => sq_nonneg _)
  have hD : (∑ i, ∑ j, z i * z j * AdmWindow.VPhiR (AMW.WAM P T) (γ i - γ j)) =
      L * ((AMW.rhoAM * AMW.MAM)⁻¹ *
        ∫ s, realizedWeight P T s *
          ∑ i, ∑ j, z i * z j * cos (2 * π * (y i - y j) * s)) := by
    rw [cosine_integral hW γ z,
      change_scale (fun u => AMW.WAM P T u ^ 2 *
        ∑ i, ∑ j, z i * z j * cos ((γ i - γ j) * u)) hL]
    congr 1
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun s => ?_)
    have harg : ∀ i j, (γ i - γ j) * (L * s) = 2 * π * (y i - y j) * s := by
      intro i j
      dsimp [y]
      field_simp <;> ring
    simp only [harg, realizedWeight]
    change _ = (AMW.rhoAM * AMW.MAM)⁻¹ *
      (AMW.rhoAM * AMW.MAM * AMW.WAM P T (L * s) ^ 2 * _)
    field_simp [AMMajorant.rho_pos.ne', AMW.MAM_pos.ne'] <;> ring
  have hE := scaled_separated_bound ι y z (realizedWeight P T) hsep
    (realizedWeight_measurable hP T h8) (realizedWeight_nonneg P T)
    (realizedWeight_le hP T h8)
  rw [hA]
  calc
    _ ≤ (a * L ^ 2)⁻¹ * (L * (L * ((AMW.rhoAM * AMW.MAM)⁻¹ *
        ((1253 / 650) * ∑ i, z i ^ 2)))) := by
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hc.le)
      refine hB.trans ?_
      rw [hD]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hE (inv_nonneg.mpr
            (mul_nonneg AMMajorant.rho_pos.le AMW.MAM_pos.le))) hL.le) hL.le
    _ = _ := by
      dsimp [a]
      field_simp [hL.ne', ha.ne', AMMajorant.rho_pos.ne', AMW.MAM_pos.ne']
      <;> ring
lemma normalization_limit_identity : AMW.rhoAM * AMW.MAM * AMW.aInf = 1 := by
  rw [AMW.aInf_eq]
  change (1 / AMW.K0AM) * AMW.MAM * (AMW.K0AM / AMW.MAM) = 1
  field_simp [AMW.K0AM_pos.ne', AMW.MAM_pos.ne']
/-- The finite-height normalization tends to one; retain explicit slack51/50. -/
theorem eventually_normalization {P : Params} (hP : P.Valid) :
    ∀ᶠ T in atTop, 0 < (AMW.atAM P T).a T ∧
      (AMW.rhoAM * AMW.MAM * (AMW.atAM P T).a T)⁻¹ ≤ (51 / 50 : ℝ) := by
  have ht : Tendsto (fun T => (AMW.atAM P T).a T) atTop (𝓝 AMW.aInf) := by
    convert AMW.tendsto_aW hP using 1
    funext T
    rw [AMW.atAM_a hP T] <;> rfl
  have hnear : (50 / 51 : ℝ) * AMW.aInf < AMW.aInf := by
    nlinarith [AMW.aInf_pos]
  filter_upwards [ht.eventually (lt_mem_nhds hnear)] with T hT
  have ha : 0 < (AMW.atAM P T).a T :=
    lt_trans (mul_pos (by norm_num) AMW.aInf_pos) hT
  refine ⟨ha, ?_⟩
  have hr : 0 < AMW.rhoAM * AMW.MAM := mul_pos AMMajorant.rho_pos AMW.MAM_pos
  have hh := mul_le_mul_of_nonneg_left hT.le hr.le
  have hi := normalization_limit_identity
  rw [inv_eq_one_div, div_le_iff₀ (mul_pos hr ha)]
  nlinarith only [hh, hi]
theorem eventually_realKernel_form_le {P : Params} (hP : P.Valid) :
    ∀ᶠ T in atTop, 0 < (AMW.atAM P T).a T ∧
      ∀ (ι : Type) [Fintype ι] (γ z : ι → ℝ),
        (∀ i j, i ≠ j → 17 / 20 ≤
          |P.L T * (γ i - T) / (2 * π) - P.L T * (γ j - T) / (2 * π)|) →
        (∑ i, ∑ j, z i * realKernel P T (γ i) (γ j) * z j) ≤
          (63903 / 32500) * ∑ i, z i ^ 2 := by
  filter_upwards [Zeta23.ThmD.eventually_w8 hP, eventually_normalization hP] with T h8 hnorm
  refine ⟨hnorm.1, ?_⟩
  intro ι _ γ z hsep
  have h := realKernel_form_le hP T h8 hnorm.1 ι γ z hsep
  have hn : 0 ≤ ∑ i, z i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hnorm' := mul_le_mul_of_nonneg_right hnorm.2
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1253 / 650) hn)
  calc
    _ ≤ _ := h
    _ ≤ (51 / 50 : ℝ) * ((1253 / 650) * ∑ i, z i ^ 2) := by
      simpa only [mul_assoc] using hnorm'
    _ = (63903 / 32500) * ∑ i, z i ^ 2 := by ring
/-- Exact identification with the retained matrix used by the AM counting consumer. -/
theorem gram_re_eq (Z : ZeroConfig) {P : Params} (hP : P.Valid) (T : ℝ)
    (ha : 0 < (AMW.atAM P T).a T)
    (u v : Zeta23Ext.Bridge.retained Z (AMW.atAM P T) T) :
    (Zeta23Ext.Bridge.gram Z (AMW.atAM P T) T u v).re =
      realKernel P T (u.1 : ℂ).im (v.1 : ℂ).im := by
  have hc : 0 ≤ Zeta23Ext.Bridge.aL2 (AMW.atAM P T) T := by
    unfold Zeta23Ext.Bridge.aL2
    exact mul_nonneg ha.le (sq_nonneg _)
  rw [Zeta23Ext.Bridge.gram_apply Z (AMW.atAM P T) T
    (Zeta23Ext.Bridge.phiHatReal_atAM hP T) hc, Complex.ofReal_re]
  simp only [Zeta23Ext.Bridge.aL2, Zeta23Ext.Bridge.atAM_L,
    Zeta23Ext.Bridge.atAM_phiHatR_eq hP T] <;> rfl
theorem eventually_gram_form_le (Z : ZeroConfig) :
    ∀ᶠ T in atTop, ∀ (ι : Type) [Fintype ι]
      (e : ι → Zeta23Ext.Bridge.retained Z (Zeta23Ext.Bridge.mtParams T) T)
      (z : ι → ℝ),
      (∀ i j, i ≠ j → 17 / 20 ≤
        |Zeta23Ext.Bridge.xret Z (Zeta23Ext.Bridge.mtParams T) T (e i) -
          Zeta23Ext.Bridge.xret Z (Zeta23Ext.Bridge.mtParams T) T (e j)|) →
      (∑ i, ∑ j, z i *
        (Zeta23Ext.Bridge.gram Z (Zeta23Ext.Bridge.mtParams T) T (e i) (e j)).re * z j)
        ≤ (63903 / 32500) * ∑ i, z i ^ 2 := by
  have hP : (paramsOf stdProfile 1).Valid :=
    paramsOf_valid taperProfile_stdProfile one_pos le_rfl
  filter_upwards [eventually_realKernel_form_le hP] with T hT
  intro ι _ e z hsep
  have hs : ∀ i j, i ≠ j → 17 / 20 ≤
      |(paramsOf stdProfile 1).L T * ((e i).1.val.im - T) / (2 * π) -
        (paramsOf stdProfile 1).L T * ((e j).1.val.im - T) / (2 * π)| := hsep
  have h := hT.2 ι (fun i => ((e i).1 : ℂ).im) z hs
  have heq : ∀ i j,
      (Zeta23Ext.Bridge.gram Z (Zeta23Ext.Bridge.mtParams T) T (e i) (e j)).re =
        realKernel (paramsOf stdProfile 1) T ((e i).1 : ℂ).im ((e j).1 : ℂ).im :=
    fun i j => gram_re_eq Z hP T hT.1 (e i) (e j)
  simpa only [heq] using h
end Opeth.AMSeparatedGram
end
section
open scoped BigOperators ComplexOrder
open Real
noncomputable section
namespace Meshuggah
end Meshuggah
end
section
open Zeta23.ZeroSide.RankTraceMult
namespace Meshuggah.Gram
end Meshuggah.Gram
end
section
noncomputable section
open Matrix Finset RHLinalg
open scoped ComplexOrder BigOperators
namespace Meshuggah.Gram
@[simp] lemma sincN_zero : sincN 0 = 1 := by simp [sincN]
section RealEntries
variable {τ : Type*} [Fintype τ]
end RealEntries
namespace GramData
variable {ι : Type*} {y : ι → ℝ} {lab : ι → Fin 2} {κ : ι → ι → ℝ} {η : ℝ} {G : Matrix ι ι ℂ}
end GramData
end Meshuggah.Gram
end
section
noncomputable section
set_option linter.unusedSectionVars false
open Matrix Finset RHLinalg Polynomial
open scoped ComplexOrder BigOperators
open Zeta23.ZeroSide.RankTraceMult
namespace Meshuggah.Gram
variable {𝕜 : Type*} [RCLike 𝕜] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {σ : Type*} [Fintype σ] [DecidableEq σ]
section Blocks
variable {β : Type*} [Fintype β] [DecidableEq β] (f : ι → β)
def blockOf (G : Matrix ι ι 𝕜) (k : β) : Matrix {i // f i = k} {i // f i = k} 𝕜 :=
  G.submatrix Subtype.val Subtype.val
@[simp] lemma blockOf_apply (G : Matrix ι ι 𝕜) (k : β) (a b : {i // f i = k}) :
    blockOf f G k a b = G a b := rfl
end Blocks
end Meshuggah.Gram
end
section
noncomputable section
open Matrix Finset RHLinalg
open scoped ComplexOrder BigOperators
namespace Meshuggah.Gram
theorem eigenvalues_le_of_real_form {τ : Type*} [Fintype τ] [DecidableEq τ] {A : Matrix τ τ ℂ}
    (hA : A.IsHermitian) {B : τ → τ → ℝ} (hAB : ∀ a b, A a b = (B a b : ℂ)) {c : ℝ}
    (hform : ∀ x : τ → ℝ, ∑ a, ∑ b, x a * B a b * x b ≤ c * ∑ a, x a ^ 2) (k : τ) :
    hA.eigenvalues k ≤ c := by
  have h1 : ‖hA.eigenvectorBasis k‖ = 1 := hA.eigenvectorBasis.orthonormal.1 k
  have h2 := EuclideanSpace.norm_eq (hA.eigenvectorBasis k)
  rw [h1] at h2
  have heig := hA.eigenvalues_eq k
  set v : τ → ℂ := ⇑(hA.eigenvectorBasis k) with hv
  have h3 : ∑ a, ‖v a‖ ^ 2 = 1 := Real.sqrt_eq_one.1 h2.symm
  have hnorm : ∑ a, (v a).re ^ 2 + ∑ a, (v a).im ^ 2 = 1 := by
    have h6 : ∀ a, (v a).re ^ 2 + (v a).im ^ 2 = ‖v a‖ ^ 2 := fun a => by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun a _ => h6 a, h3]
  have heq : hA.eigenvalues k
      = ∑ a, ∑ b, (v a).re * B a b * (v b).re + ∑ a, ∑ b, (v a).im * B a b * (v b).im := by
    rw [heig]
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, RCLike.star_def, hAB, Finset.mul_sum,
      map_sum, RCLike.re_to_complex]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.mul_im]
    ring
  have hre := hform fun a => (v a).re
  have him := hform fun a => (v a).im
  calc hA.eigenvalues k
      = ∑ a, ∑ b, (v a).re * B a b * (v b).re + ∑ a, ∑ b, (v a).im * B a b * (v b).im := heq
    _ ≤ c * ∑ a, (v a).re ^ 2 + c * ∑ a, (v a).im ^ 2 := add_le_add hre him
    _ = c := by rw [← mul_add, hnorm, mul_one]
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {β : Type*} [Fintype β] [DecidableEq β]
  {y : ι → ℝ} {lab : ι → Fin 2} {κ : ι → ι → ℝ} {η : ℝ} {G : Matrix ι ι ℂ}
end Meshuggah.Gram
end
section
/-
Actual AM separated-block spectral bound.

The AM definitions and proofs retain the attribution and licenses in
Attempt016Base and AMSeparatedGram. The only spectral conversion used
here is Kristian Muri Knausgard's generic real-form eigenvalue lemma;
no multiplicity-weighted old-window operator is imported as a premise.


principal block of the same actual retained Gram matrix.
-/
noncomputable section
open Matrix Filter Topology Zeta23
open Zeta23Ext.Bridge
open scoped BigOperators
namespace Opeth.AMSeparatedSpectrum
open Classical
/-- Actual retained AM Gram entries are real, without any limiting error. -/
theorem gram_entry_eq_re (Z : ZeroConfig) {P : Params} (hP : P.Valid)
    (T : ℝ) (ha : 0 < (AMW.atAM P T).a T)
    (u v : retained Z (AMW.atAM P T) T) :
    gram Z (AMW.atAM P T) T u v =
      ((gram Z (AMW.atAM P T) T u v).re : ℂ) := by
  have hc : 0 ≤ aL2 (AMW.atAM P T) T := by
    unfold aL2
    exact mul_nonneg ha.le (sq_nonneg _)
  simp only [gram_apply Z (AMW.atAM P T) T (phiHatReal_atAM hP T) hc,
    Complex.ofReal_re]
theorem eventually_submatrix_eigenvalues_le (Z : ZeroConfig) :
    ∀ᶠ T in atTop, ∀ (ι : Type) [Fintype ι] [DecidableEq ι]
      (e : ι → retained Z (mtParams T) T),
      (∀ i j, i ≠ j → 17 / 20 ≤
        |xret Z (mtParams T) T (e i) - xret Z (mtParams T) T (e j)|) →
      ∀ k : ι,
        ((gram_isHermitian Z (mtParams T) T).submatrix e).eigenvalues k ≤
          (63903 / 32500 : ℝ) := by
  have hP : (paramsOf stdProfile 1).Valid :=
    paramsOf_valid taperProfile_stdProfile one_pos le_rfl
  filter_upwards [AMSeparatedGram.eventually_normalization hP,
    AMSeparatedGram.eventually_gram_form_le Z] with T hnorm hform
  intro ι _ _ e hsep k
  have hreal : ∀ i j : ι,
      ((gram Z (mtParams T) T).submatrix e e) i j =
        ((gram Z (mtParams T) T (e i) (e j)).re : ℂ) :=
    fun i j => gram_entry_eq_re Z hP T hnorm.1 (e i) (e j)
  exact Meshuggah.Gram.eigenvalues_le_of_real_form
    ((gram_isHermitian Z (mtParams T) T).submatrix e) hreal
    (fun z => hform ι e z hsep) k
theorem eventually_submatrix_eigenvalues_le_two (Z : ZeroConfig) :
    ∀ᶠ T in atTop, ∀ (ι : Type) [Fintype ι] [DecidableEq ι]
      (e : ι → retained Z (mtParams T) T),
      (∀ i j, i ≠ j → 17 / 20 ≤
        |xret Z (mtParams T) T (e i) - xret Z (mtParams T) T (e j)|) →
      ∀ k : ι,
        ((gram_isHermitian Z (mtParams T) T).submatrix e).eigenvalues k ≤ 2 := by
  filter_upwards [eventually_submatrix_eigenvalues_le Z] with T hT
  intro ι _ _ e hsep k
  exact (hT ι e hsep k).trans (by norm_num)
theorem eventually_principal_eigenvalues_le_two (Z : ZeroConfig) :
    ∀ᶠ T in atTop, ∀ S : Finset (retained Z (mtParams T) T),
      (∀ i j : S, i ≠ j → 17 / 20 ≤
        |xret Z (mtParams T) T i.1 - xret Z (mtParams T) T j.1|) →
      ∀ k : S,
        ((gram_isHermitian Z (mtParams T) T).submatrix
          (Subtype.val : S → retained Z (mtParams T) T)).eigenvalues k ≤ 2 := by
  filter_upwards [eventually_submatrix_eigenvalues_le_two Z] with T hT
  intro S hsep k
  exact hT S Subtype.val hsep k
end Opeth.AMSeparatedSpectrum
end
section
/-
Concrete close-pair lower bound for Samuel Lavery's attempt-016 AM kernel.
The imported definitions and rational constants retain their Apache-2.0
and transitive notices in Attempt016Base. This argument uses the full sinc
formula, including all removable-pole points, and does not use Simple673.K.

Source-only draft: no compilation or kernel-acceptance claim.
-/
noncomputable section
open Real MeasureTheory
open scoped BigOperators
namespace Opeth.AMClosePair
lemma KMT_eq_integral (t : ℝ) :
    AMW.KMT t = ∫ s in (-(1 : ℝ) / 2)..(1 / 2),
      cos (sqrt 2 * s) * cos (2 * π * t * s) := by
  have hp : ∀ s : ℝ, cos (sqrt 2 * s) * cos (2 * π * t * s) =
      (cos ((sqrt 2 - 2 * π * t) * s) +
        cos ((sqrt 2 + 2 * π * t) * s)) / 2 := by
    intro s
    rw [sub_mul, add_mul, cos_sub, cos_add]
    ring
  have hi₁ : IntervalIntegrable (fun s : ℝ => cos ((sqrt 2 - 2 * π * t) * s))
      volume (-(1 : ℝ) / 2) (1 / 2) :=
    (by fun_prop : Continuous fun s : ℝ => cos ((sqrt 2 - 2 * π * t) * s)).intervalIntegrable _ _
  have hi₂ : IntervalIntegrable (fun s : ℝ => cos ((sqrt 2 + 2 * π * t) * s))
      volume (-(1 : ℝ) / 2) (1 / 2) :=
    (by fun_prop : Continuous fun s : ℝ => cos ((sqrt 2 + 2 * π * t) * s)).intervalIntegrable _ _
  simp_rw [hp]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_add hi₁ hi₂,
    AMW.integral_cos_mul_sinc, AMW.integral_cos_mul_sinc]
  rfl
lemma KMT_ge_at_sep {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 17 / 20) :
    AMW.KMT (17 / 20) ≤ AMW.KMT t := by
  rw [KMT_eq_integral, KMT_eq_integral]
  apply intervalIntegral.integral_mono_on (by norm_num)
    ((by fun_prop : Continuous fun s : ℝ =>
      cos (sqrt 2 * s) * cos (2 * π * (17 / 20) * s)).intervalIntegrable _ _)
    ((by fun_prop : Continuous fun s : ℝ =>
      cos (sqrt 2 * s) * cos (2 * π * t * s)).intervalIntegrable _ _)
  intro s hs
  have hsabs : |s| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hs.1], hs.2⟩
  have hs2 : s ^ 2 ≤ 1 / 4 := by nlinarith [hs.1, hs.2]
  have hc0 : 0 ≤ cos (sqrt 2 * s) := by
    linarith [AMW.cos_sqrt2_ge (s := s)]
  have harg0 : 0 ≤ 2 * π * t * |s| := by positivity
  have harg1 : 2 * π * (17 / 20) * |s| ≤ π := by
    have h := mul_le_mul_of_nonneg_left hsabs
      (show 0 ≤ 2 * π * (17 / 20 : ℝ) by positivity)
    nlinarith only [h, pi_pos]
  have harg : 2 * π * t * |s| ≤ 2 * π * (17 / 20) * |s| := by
    have h := mul_le_mul_of_nonneg_right ht1
      (show 0 ≤ 2 * π * |s| by positivity)
    nlinarith only [h]
  have hc := Real.cos_le_cos_of_nonneg_of_le_pi harg0 harg1 harg
  have he (a : ℝ) (ha : 0 ≤ a) :
      cos (2 * π * a * s) = cos (2 * π * a * |s|) := by
    calc cos (2 * π * a * s) = cos |2 * π * a * s| := (Real.cos_abs _).symm
      _ = _ := by rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * π * a)]
  rw [he (17 / 20) (by norm_num), he t ht0]
  exact mul_le_mul_of_nonneg_left hc hc0
lemma normalized_KMT_at_sep_ge :
    (1 / 5 : ℝ) ≤ AMW.KMT (17 / 20) / AMW.K0AM := by
  set z : ℝ := π * (17 / 20)
  set y : ℝ := π * (3 / 20)
  have hz0 : 0 ≤ z := by dsimp [z]; positivity
  have hy0 : 0 ≤ y := by dsimp [y]; positivity
  have hzlo : (8 / 3 : ℝ) ≤ z := by
    dsimp [z]; linarith [AMMajorant.pi_coarse.1]
  have hzhi : z ≤ (187 / 70 : ℝ) := by
    dsimp [z]; linarith [AMMajorant.pi_coarse.2]
  have hylo : (471 / 1000 : ℝ) ≤ y := by
    dsimp [y]; linarith [AMMajorant.pi_coarse.1]
  have hyhi : y ≤ (33 / 70 : ℝ) := by
    dsimp [y]; linarith [AMMajorant.pi_coarse.2]
  have hy2 : y ^ 2 ≤ (33 / 70 : ℝ) ^ 2 := by
    have h := mul_nonneg (sub_nonneg.mpr hyhi)
      (show 0 ≤ 33 / 70 + y by positivity)
    nlinarith only [h]
  have hy3 : y ^ 3 ≤ (33 / 70 : ℝ) ^ 3 := by
    have h := mul_nonneg (sub_nonneg.mpr hyhi)
      (show 0 ≤ (33 / 70 : ℝ) ^ 2 + (33 / 70) * y + y ^ 2 by positivity)
    nlinarith only [h]
  have hcos : (22 / 25 : ℝ) ≤ cos y := by
    nlinarith only [Real.one_sub_sq_div_two_le_cos (x := y), hy2]
  have hsin : (9 / 20 : ℝ) ≤ sin y := by
    have h := Meshuggah.Majorant.sinPoly_le_sin hy0 0
    norm_num [Meshuggah.Majorant.sinPoly] at h
    nlinarith only [h, hylo, hy3]
  have hgam : (4 / 5 : ℝ) ≤ AMW.gamAM := by
    linarith [AMW.G.gamAM_bounds.1]
  have hgam0 : 0 ≤ AMW.gamAM := by linarith
  have hgz : (4 / 5 : ℝ) * (8 / 3) ≤ AMW.gamAM * z :=
    mul_le_mul hgam hzlo (by norm_num) hgam0
  have hprod : ((4 / 5 : ℝ) * (8 / 3)) * (9 / 20) ≤
      (AMW.gamAM * z) * sin y :=
    mul_le_mul hgz hsin (by norm_num) (mul_nonneg hgam0 hz0)
  have hnum : (14 / 5 : ℝ) ≤ cos y + 2 * AMW.gamAM * z * sin y := by
    nlinarith only [hcos, hprod]
  have hden0 : 0 < 2 * z ^ 2 - 1 := by
    have h := mul_nonneg (sub_nonneg.mpr hzlo)
      (show 0 ≤ z + 8 / 3 by positivity)
    nlinarith only [h]
  have hdenhi : 2 * z ^ 2 - 1 ≤ (32519 / 2450 : ℝ) := by
    have h := mul_nonneg (sub_nonneg.mpr hzhi)
      (show 0 ≤ 187 / 70 + z by positivity)
    nlinarith only [h]
  have hD : AMW.mD (17 / 20) ≠ 0 := by
    change 1 - 2 * z ^ 2 ≠ 0
    intro he
    linarith only [hden0, he]
  have hcosz : cos z = -cos y := by
    have he : z = π - y := by dsimp [z, y]; ring
    rw [he, Real.cos_pi_sub]
  have hsinz : sin z = sin y := by
    have he : z = π - y := by dsimp [z, y]; ring
    rw [he, Real.sin_pi_sub]
  have heq : AMW.KMT (17 / 20) / AMW.K0AM =
      (cos y + 2 * AMW.gamAM * z * sin y) / (2 * z ^ 2 - 1) := by
    rw [AMW.KMT_eq_ND hD]
    change (AMW.K0AM * ((cos z - 2 * AMW.gamAM * z * sin z) / (1 - 2 * z ^ 2))) /
      AMW.K0AM = _
    rw [hcosz, hsinz]
    rw [show (1 : ℝ) - 2 * z ^ 2 = -(2 * z ^ 2 - 1) by ring]
    field_simp [AMW.K0AM_pos.ne', ne_of_gt hden0] <;> ring
  rw [heq, le_div_iff₀ hden0]
  nlinarith only [hnum, hdenhi]
lemma kernel_eq_KMT_add_correction (t : ℝ) :
    AMW.kfunAM t = AMW.KMT t / AMW.K0AM +
      AMW.rhoAM * ∑ n ∈ Finset.range 16, (AMW.cAM (n + 1) : ℝ) * AMW.Tj n t := by
  unfold AMW.kfunAM
  rw [AMW.K0AM_eq, AMW.KfunAM_eq_sinc, Finset.sum_range_succ',
    AMW.cAM_zero, AMW.ωAM_zero, one_mul]
  have hk : (sinc ((sqrt 2 - 2 * π * t) / 2) + sinc ((sqrt 2 + 2 * π * t) / 2)) / 2 =
      AMW.KMT t := rfl
  rw [hk]
  have hs : ∀ n ∈ Finset.range 16,
      (AMW.cAM (n + 1) : ℝ) *
        ((sinc ((AMW.ωAM (n + 1) - 2 * π * t) / 2) +
          sinc ((AMW.ωAM (n + 1) + 2 * π * t) / 2)) / 2) =
      (AMW.cAM (n + 1) : ℝ) * AMW.Tj n t := by
    intro n _
    rw [AMW.term_sinc]
    rfl
  rw [Finset.sum_congr rfl hs]
  unfold AMW.rhoAM
  ring
/- (bridge-port 2026-10-20) the correction is bounded through the closed form
`Tj n t = (-1)^(n+1) t sin(πt) / (π (t² - (n+1)²))` on `[0, 17/20]` instead of `|Tj| ≤ 1`, so the window condition is
`∑ |c_j| bTs (j-1) ≤ 0.075/1.09` rather than `∑ |c_j| ≤ 0.075/1.09`. -/
lemma Tj_closed (n : ℕ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    AMW.Tj n t = (-1) ^ (n + 1) * (t * sin (π * t)) / (π * (t ^ 2 - ((n : ℝ) + 1) ^ 2)) := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have ha : t - ((n : ℝ) + 1) ≠ 0 := by intro h; linarith
  have hb : t + ((n : ℝ) + 1) ≠ 0 := by intro h; linarith
  have hc : t ^ 2 - ((n : ℝ) + 1) ^ 2 ≠ 0 := by
    rw [show t ^ 2 - ((n : ℝ) + 1) ^ 2 = (t - ((n : ℝ) + 1)) * (t + ((n : ℝ) + 1)) by ring]
    exact mul_ne_zero ha hb
  have e1 : sin (π * (t - ((n : ℝ) + 1))) = (-1) ^ (n + 1) * sin (π * t) := by
    rw [show π * (t - ((n : ℝ) + 1)) = π * t - ((n + 1 : ℕ) : ℝ) * π by push_cast; ring,
      Real.sin_sub_nat_mul_pi]
  have e2 : sin (π * (t + ((n : ℝ) + 1))) = (-1) ^ (n + 1) * sin (π * t) := by
    rw [show π * (t + ((n : ℝ) + 1)) = π * t + ((n + 1 : ℕ) : ℝ) * π by push_cast; ring,
      Real.sin_add_nat_mul_pi]
  unfold AMW.Tj
  rw [Real.sinc_of_ne_zero (mul_ne_zero Real.pi_ne_zero ha),
    Real.sinc_of_ne_zero (mul_ne_zero Real.pi_ne_zero hb), e1, e2]
  have hpi := Real.pi_ne_zero
  field_simp
  ring
def bTs (n : ℕ) : ℝ := if n = 0 then 17 / 37 else (17 / 20) / ((157 / 50) * (((n : ℝ) + 1) ^ 2 - 289 / 400))
lemma Tj_abs_le_sep (n : ℕ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 17 / 20) : |AMW.Tj n t| ≤ bTs n := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hpi := Real.pi_gt_d2
  have hpi0 := Real.pi_pos
  rw [Tj_closed n ht0 (by linarith)]
  have hmt : 0 < ((n : ℝ) + 1) ^ 2 - t ^ 2 := by nlinarith
  have hden : 0 < π * (((n : ℝ) + 1) ^ 2 - t ^ 2) := mul_pos hpi0 hmt
  have habs : |(-1) ^ (n + 1) * (t * sin (π * t)) / (π * (t ^ 2 - ((n : ℝ) + 1) ^ 2))|
      = t * |sin (π * t)| / (π * (((n : ℝ) + 1) ^ 2 - t ^ 2)) := by
    rw [abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_mul, abs_of_nonneg ht0,
      show π * (t ^ 2 - ((n : ℝ) + 1) ^ 2) = -(π * (((n : ℝ) + 1) ^ 2 - t ^ 2)) by ring, abs_neg,
      abs_of_pos hden]
  rw [habs, div_le_iff₀ hden]
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · rw [show bTs 0 = 17 / 37 from if_pos rfl]
    simp only [Nat.cast_zero, zero_add, one_pow]
    have hs0 : 0 ≤ sin (π * t) := Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith)
    have hs1 : sin (π * t) ≤ π * (1 - t) := by
      have h := Real.sin_le (x := π - π * t) (by nlinarith)
      rw [Real.sin_pi_sub] at h
      linarith
    rw [abs_of_nonneg hs0]
    have h1 : t * sin (π * t) ≤ t * (π * (1 - t)) := mul_le_mul_of_nonneg_left hs1 ht0
    have h2 : 0 ≤ π * (1 - t) * (17 / 20 - t) := mul_nonneg (by nlinarith) (by linarith)
    nlinarith
  · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hpos
    simp only [bTs, if_neg (Nat.pos_iff_ne_zero.mp hpos)]
    have hD : 0 < (157 / 50 : ℝ) * (((n : ℝ) + 1) ^ 2 - 289 / 400) := by nlinarith
    have hs : t * |sin (π * t)| ≤ 17 / 20 := by
      have := Real.abs_sin_le_one (π * t)
      nlinarith [abs_nonneg (sin (π * t))]
    have hDle : (157 / 50 : ℝ) * (((n : ℝ) + 1) ^ 2 - 289 / 400) ≤ π * (((n : ℝ) + 1) ^ 2 - t ^ 2) := by
      have h289 : t ^ 2 ≤ 289 / 400 := by nlinarith
      nlinarith
    rw [div_mul_eq_mul_div, le_div_iff₀ hD]
    nlinarith [mul_le_mul_of_nonneg_right hs hD.le, abs_nonneg (sin (π * t))]
lemma correction_abs_le {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 17 / 20) :
    |AMW.rhoAM * ∑ n ∈ Finset.range 16, (AMW.cAM (n + 1) : ℝ) * AMW.Tj n t|
      ≤ 187499999 / 2500000000 := by
  have hs : |∑ n ∈ Finset.range 16, (AMW.cAM (n + 1) : ℝ) * AMW.Tj n t|
      ≤ ∑ n ∈ Finset.range 16, |(AMW.cAM (n + 1) : ℝ)| * bTs n := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n _ => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (Tj_abs_le_sep n ht0 ht1) (abs_nonneg _)
  have hB : ∑ n ∈ Finset.range 16, |(AMW.cAM (n + 1) : ℝ)| * bTs n ≤ 8571473 / 1000000000 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, AMW.cAM, AMW.cAMn, bTs]
    norm_num [abs_div]
  rw [abs_mul, abs_of_pos AMMajorant.rho_pos]
  have h := mul_le_mul_of_nonneg_left (hs.trans hB) AMMajorant.rho_pos.le
  nlinarith only [h, AMMajorant.rho_le]
lemma kernel_ge_nonneg {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 17 / 20) :
    (312500001 / 2500000000 : ℝ) ≤ AMW.kfunAM t := by
  have hbase := div_le_div_of_nonneg_right (KMT_ge_at_sep ht0 ht1) AMW.K0AM_pos.le
  have hcorr := (abs_le.mp (correction_abs_le ht0 ht1)).1
  rw [kernel_eq_KMT_add_correction]
  linarith [normalized_KMT_at_sep_ge]
theorem kernel_ge_one_eighth {t : ℝ} (ht : |t| ≤ 17 / 20) :
    (1 / 8 : ℝ) ≤ AMW.kfunAM t := by
  by_cases ht0 : 0 ≤ t
  · have h := kernel_ge_nonneg ht0 ((le_abs_self t).trans ht)
    linarith
  · have htneg : t < 0 := lt_of_not_ge ht0
    have h := kernel_ge_nonneg (neg_nonneg.mpr htneg.le)
      ((neg_le_abs t).trans ht)
    have he : AMW.kfunAM (-t) = AMW.kfunAM t := by
      unfold AMW.kfunAM
      rw [AMW.KfunAM_neg]
    rw [he] at h
    linarith
theorem kernel_square_ge {t : ℝ} (ht : |t| ≤ 17 / 20) :
    (1 / 64 : ℝ) ≤ AMW.kfunAM t ^ 2 := by
  have h := kernel_ge_one_eighth ht
  nlinarith [sq_nonneg (AMW.kfunAM t - 1 / 8)]
end Opeth.AMClosePair
end
section
open scoped BigOperators
namespace Pantera.Transfer
end Pantera.Transfer
end
section
open scoped BigOperators
open Finset
namespace Pantera.Transfer
end Pantera.Transfer
end
section
open scoped BigOperators
namespace Meshuggah.Transfer
end Meshuggah.Transfer
end
section
open scoped BigOperators
open Finset
namespace Meshuggah.Transfer
end Meshuggah.Transfer
end
section
open scoped BigOperators
open Finset
namespace Meshuggah.Transfer
end Meshuggah.Transfer
end
section
open scoped BigOperators
open Finset
namespace Pantera.Transfer
end Pantera.Transfer
end
section
open scoped BigOperators
open Finset
namespace Pantera
namespace Transfer
end Transfer
end Pantera
end
section
/-
Copyright (c) 2026 R. Arun Chandru. Released under Apache-2.0.
Adapted from Samuel Lavery's attempt-016 band_close/block_defect proofs
and Kristian Muri Knausgard's Simple673 finite-neighbour count, both 2026,
Apache-2.0. Preserve the imported developments' attribution and notices.
Changes: full defect on a spectrum bounded by two; charge entry errors
only on the actual fourteen-neighbour band, not all ordered pairs.

-/
noncomputable section
open Matrix Finset RHLinalg
open scoped ComplexOrder BigOperators
open Zeta23Ext.StableRankTrace Zeta23Ext.Bridge Zeta23Ext.BridgeW
namespace Opeth.AMSparseDefect
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
theorem defect_nonneg {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    0 ≤ defect hA := by
  rw [defect, rtrace_specMap]
  exact sum_nonneg (fun i _ => Psi_nonneg _)
theorem offdiag_le_defect_of_spectrum_le_two {A : Matrix ι ι ℂ}
    (hA : A.IsHermitian) (hcap : ∀ i, hA.eigenvalues i ≤ 2) :
    offDiagSqOn A univ ≤ defect hA := by
  unfold defect
  rw [rtrace_specMap]
  have hsum : ∑ i, Psi (hA.eigenvalues i) =
      ∑ i, (hA.eigenvalues i - 1) ^ 2 :=
    sum_congr rfl (fun i _ => by simp [Psi, hcap i])
  have hfrob := frobSq_specMap hA (fun t => t - 1)
  rw [specMap_sub_one] at hfrob
  rw [hsum, ← hfrob]
  exact offDiagSqOn_le_frobSq_sub_one A
end Opeth.AMSparseDefect
end
section
/-
Copyright (c) 2026 R. Arun Chandru. Released under Apache-2.0.
Uses the attributed AM band certificate interface in Attempt016Base and
the linear-error comparison in AMSparseDefect. No certificate premise is
silently replaced by a numerical sample or by a different kernel.

-/
noncomputable section
open Matrix Finset RHLinalg
open scoped ComplexOrder BigOperators
open Zeta23Ext.StableRankTrace Zeta23Ext.Bridge Zeta23Ext.BridgeW
end
section
open Finset
namespace Meshuggah.Gram
variable {ι : Type*}
structure IsCloseMatching (y : ι → ℝ) (d : ℝ) (σ : ι → ι) : Prop where
  invol : ∀ i, σ (σ i) = i
  close : ∀ i, σ i ≠ i → |y i - y (σ i)| < d
lemma IsCloseMatching.id (y : ι → ℝ) (d : ℝ) : IsCloseMatching y d (fun i => i) :=
  ⟨fun _ => rfl, fun _ h => absurd rfl h⟩
lemma IsCloseMatching.addPair [DecidableEq ι] {y : ι → ℝ} {d : ℝ} {σ : ι → ι}
    (hσ : IsCloseMatching y d σ) {i j : ι} (hi : σ i = i) (hj : σ j = j) (hij : i ≠ j)
    (hd : |y i - y j| < d) :
    IsCloseMatching y d (fun x => if x = i then j else if x = j then i else σ x) := by
  refine ⟨fun x => ?_, fun x hx => ?_⟩
  · by_cases hxi : x = i
    · subst hxi
      simp [hij.symm]
    · by_cases hxj : x = j
      · subst hxj
        simp [hxi]
      · have h1 : σ x ≠ i := fun h => hxi (by rw [← hσ.invol x, h, hi])
        have h2 : σ x ≠ j := fun h => hxj (by rw [← hσ.invol x, h, hj])
        simp [hxi, hxj, h1, h2, hσ.invol x]
  · by_cases hxi : x = i
    · subst hxi
      simpa using hd
    · by_cases hxj : x = j
      · subst hxj
        simp only [if_neg hxi, if_true]
        rw [abs_sub_comm]; exact hd
      · simp only [if_neg hxi, if_neg hxj] at hx ⊢
        exact hσ.close x hx
theorem exists_maximal_matching [Fintype ι] [DecidableEq ι] (y : ι → ℝ) (d : ℝ) :
    ∃ σ : ι → ι, IsCloseMatching y d σ ∧
      ∀ i j, σ i = i → σ j = j → i ≠ j → d ≤ |y i - y j| := by
  classical
  obtain ⟨σ, hσmem, hσmax⟩ := Finset.exists_max_image
    (Finset.univ.filter fun σ : ι → ι => IsCloseMatching y d σ)
    (fun σ => (Finset.univ.filter fun i => σ i ≠ i).card)
    ⟨fun i => i, by simp [IsCloseMatching.id]⟩
  have hσ : IsCloseMatching y d σ := by simpa using hσmem
  refine ⟨σ, hσ, fun i j hi hj hij => ?_⟩
  by_contra hlt
  rw [not_le] at hlt
  set τ : ι → ι := fun x => if x = i then j else if x = j then i else σ x with hτ
  have hτm : IsCloseMatching y d τ := hσ.addPair hi hj hij hlt
  have hlt' : (Finset.univ.filter fun x => σ x ≠ x).card
      < (Finset.univ.filter fun x => τ x ≠ x).card := by
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨i, ?_, ?_⟩
      · simp [hτ, hij.symm]
      · simp [hi]
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      have hxi : x ≠ i := fun h => hx (h ▸ hi)
      have hxj : x ≠ j := fun h => hx (h ▸ hj)
      simpa [hτ, hxi, hxj] using hx
  exact absurd (hσmax τ (by simpa using hτm)) (not_le.2 hlt')
def matchLabel [DecidableEq ι] (σ : ι → ι) (i : ι) : Option (Sym2 ι) :=
  if σ i = i then none else some s(i, σ i)
lemma matchLabel_eq_none [DecidableEq ι] {σ : ι → ι} {i : ι} :
    matchLabel σ i = none ↔ σ i = i := by
  unfold matchLabel
  split_ifs with h <;> simp [h]
lemma matchLabel_eq_some [DecidableEq ι] {σ : ι → ι} {i : ι} {z : Sym2 ι} :
    matchLabel σ i = some z ↔ σ i ≠ i ∧ s(i, σ i) = z := by
  unfold matchLabel
  split_ifs with h <;> simp [h]
lemma matchLabel_partner [DecidableEq ι] {σ : ι → ι} (hσ : ∀ i, σ (σ i) = i) {i : ι}
    (hi : σ i ≠ i) : matchLabel σ (σ i) = some s(i, σ i) := by
  rw [matchLabel_eq_some, hσ i]
  exact ⟨fun h => hi h.symm, Sym2.eq_swap⟩
lemma eq_or_eq_of_matchLabel [DecidableEq ι] {σ : ι → ι} {i l : ι}
    (h : matchLabel σ l = some s(i, σ i)) : l = i ∨ l = σ i := by
  rw [matchLabel_eq_some] at h
  rcases Sym2.eq_iff.1 h.2 with h1 | h1
  · exact Or.inl h1.1
  · exact Or.inr h1.1
end Meshuggah.Gram
end
section
/-
Copyright (c) 2026 R. Arun Chandru. Released under Apache-2.0.
The actual AM definitions, finite defect and pinching theorem are those
of Samuel Lavery's attributed attempt-016. The maximal matching and its
labels are from Kristian Muri Knausgard's Distinct839 development.

This file combines actual AM close pairs with the same-matrix separated
remainder. It does not assert or replace the local certificate premise.

-/
noncomputable section
open Matrix Finset RHLinalg
open scoped ComplexOrder BigOperators
open Zeta23Ext.StableRankTrace Zeta23Ext.Bridge Zeta23Ext.BridgeW
namespace Opeth.AMMatching
open Meshuggah.Gram
variable {ι : Type} [Fintype ι] [DecidableEq ι]
/-- Each close pair contributes twice the desired local floor, with only
four times the entrywise error. Both ordered off-diagonal entries of the
actual matrix are retained. Neither a diagonal normalization nor a PSD
premise is needed for the existing Hermitian minimum-defect theorem. -/
theorem close_pair_block_bound {x : ι → ℝ} {G : Matrix ι ι ℂ}
    (hG : G.IsHermitian) {c δ : ℝ} (hc : c ≤ 1 / 64) (hδ : 0 ≤ δ)
    (hclose : ∀ i j, i ≠ j →
      ‖G i j - (kfun (x i - x j) : ℂ)‖ ≤ δ)
    {i j : ι} (hij : i ≠ j) (hnear : |x i - x j| ≤ 17 / 20) :
    2 * c - 4 * δ ≤ blockDefect hG {i, j} := by
  classical
  have hkij : (1 / 64 : ℝ) ≤ wfun (x i - x j) :=
    AMClosePair.kernel_square_ge hnear
  have hkji : (1 / 64 : ℝ) ≤ wfun (x j - x i) :=
    AMClosePair.kernel_square_ge (by simpa only [abs_sub_comm] using hnear)
  have heij := wfun_sub_le_norm_sq (hclose i j hij)
  have heji := wfun_sub_le_norm_sq (hclose j i hij.symm)
  have hoff : offDiagSqOn G {i, j} = ‖G i j‖ ^ 2 + ‖G j i‖ ^ 2 := by
    simp [offDiagSqOn, hij, hij.symm]
  have hmin : 2 * c - 4 * δ ≤ min 1 (offDiagSqOn G {i, j}) := by
    apply le_min
    · linarith
    · rw [hoff]
      linarith
  have hd := block_defect_of_isHermitian
    (hG.submatrix (Subtype.val : ({i, j} : Finset ι) → ι))
  rw [offDiagSqOn_submatrix] at hd
  exact hmin.trans hd
end Opeth.AMMatching
end
section
/-
Concrete counting consumer for the attempt-016 AM operator.

The imported AM tail, retained-set, and actual-zeta interfaces retain the
Samuel Lavery / Zeta23 attribution and licenses in Attempt016Base.
The sole open hypothesis below is explicitly the eventual defect bound
for that same AM retained Gram matrix. No claim is made that it has been
discharged here, or that the proposed rational has been accepted.

Source-only draft: no compilation or kernel-acceptance claim.
-/
noncomputable section
open Filter Topology
open Zeta23 Zeta23.ZeroSide Zeta23.ThmD Zeta23Ext.Bridge
end
section
/-
Actual AM operator-to-counting composition.

The AM definitions and analytic results retain the licenses and notices
in Attempt016Base and the imported AM modules. This file discharges the
same-operator, uniform-kernel, separated-spectrum, and retained-set inputs.
Its only certificate inputs are the displayed actual eight-point local
certificate, admissibility, and its exact pressure sum.


been instantiated here. No challenge acceptance claim is made.
-/
noncomputable section
open Filter Topology Zeta23
open Zeta23Ext.Bridge Zeta23Ext.BridgeW
open scoped BigOperators
end
noncomputable section
open Matrix Finset RHLinalg
open scoped ComplexOrder BigOperators
open Zeta23Ext.StableRankTrace Zeta23Ext.Bridge Zeta23Ext.BridgeW
namespace OpethN
theorem card_near_le_k (ℓ k : ℕ) (i : Fin ℓ) :
    (univ.filter fun j : Fin ℓ =>
      i ≠ j ∧ (i : ℕ) ≤ (j : ℕ) + k ∧ (j : ℕ) ≤ (i : ℕ) + k).card ≤ 2 * k := by
  have h1 : (univ.filter fun j : Fin ℓ =>
        i ≠ j ∧ (i : ℕ) ≤ (j : ℕ) + k ∧ (j : ℕ) ≤ (i : ℕ) + k).card
      ≤ ((Icc ((i : ℕ) - k) ((i : ℕ) + k)).erase (i : ℕ)).card := by
    refine card_le_card_of_injOn (fun j : Fin ℓ => (j : ℕ)) ?_ ?_
    · intro j hj
      have hj' := (mem_filter.mp (mem_coe.mp hj)).2
      refine mem_coe.mpr (mem_erase.mpr ⟨fun h => hj'.1 (Fin.ext h.symm), mem_Icc.mpr ?_⟩)
      have := hj'.2
      show (i : ℕ) - k ≤ (j : ℕ) ∧ (j : ℕ) ≤ (i : ℕ) + k
      omega
    · intro a _ b _ hab
      exact Fin.ext hab
  have h2 : ((Icc ((i : ℕ) - k) ((i : ℕ) + k)).erase (i : ℕ)).card ≤ 2 * k := by
    rw [card_erase_of_mem (mem_Icc.mpr ⟨by omega, by omega⟩), Nat.card_Icc]
    omega
  exact h1.trans h2
section Sparse
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
theorem band_close_n (n : ℕ) {x : ι → ℝ} (hx : Function.Injective x)
    {m : ℕ} (hS : (univ.image x).card = m) (hcard : Fintype.card ι = m)
    (G : Matrix ι ι ℂ) {δ : ℝ} (hδ : 0 ≤ δ)
    (hclose : ∀ i j, i ≠ j →
      ‖G i j - (kfun (x i - x j) : ℂ)‖ ≤ δ) :
    (∑ r : Fin m × Fin m,
      if r.1 ≠ r.2 ∧ (r.1 : ℕ) ≤ (r.2 : ℕ) + (n - 1) ∧
          (r.2 : ℕ) ≤ (r.1 : ℕ) + (n - 1) then
        wfun ((univ.image x).orderEmbOfFin hS r.1 -
          (univ.image x).orderEmbOfFin hS r.2) else 0)
      ≤ offDiagSqOn G univ + 4 * ((n - 1 : ℕ) : ℝ) * δ * m := by
  classical
  set e := Equiv.ofBijective _ (sRank_bijective hx hS hcard) with he
  set R : ι → ℕ := fun i => (sRank x hS i : ℕ) with hR
  set C : ι → ι → Prop := fun i j =>
    i ≠ j ∧ R i ≤ R j + (n - 1) ∧ R j ≤ R i + (n - 1) with hC
  set F : ι → ι → ℝ := fun i j =>
    if C i j then wfun (x i - x j) else 0 with hF
  have hsum : (∑ r : Fin m × Fin m,
      if r.1 ≠ r.2 ∧ (r.1 : ℕ) ≤ (r.2 : ℕ) + (n - 1) ∧
          (r.2 : ℕ) ≤ (r.1 : ℕ) + (n - 1) then
        wfun ((univ.image x).orderEmbOfFin hS r.1 -
          (univ.image x).orderEmbOfFin hS r.2) else 0) =
      ∑ i, ∑ j, F i j := by
    rw [Fintype.sum_prod_type, ← e.sum_comp]
    apply sum_congr rfl
    intro i _
    rw [← e.sum_comp]
    apply sum_congr rfl
    intro j _
    simp only [he, Equiv.ofBijective_apply, sRank_val, hF, hC, hR,
      ne_eq, (sRank_injective hx hS).eq_iff]
  have hnear (i : ι) : (univ.filter (C i)).card ≤ 2 * (n - 1) := by
    have hinj : (univ.filter (C i)).card ≤
        (univ.filter fun j : Fin m => sRank x hS i ≠ j ∧
          (sRank x hS i : ℕ) ≤ (j : ℕ) + (n - 1) ∧
          (j : ℕ) ≤ (sRank x hS i : ℕ) + (n - 1)).card := by
      apply card_le_card_of_injOn (fun j : ι => sRank x hS j)
      · intro j hj
        have hj' := (mem_filter.mp (mem_coe.mp hj)).2
        refine mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, ?_⟩)
        exact ⟨fun h => hj'.1 (sRank_injective hx hS h), hj'.2⟩
      · intro a _ b _ hab
        exact sRank_injective hx hS hab
    exact hinj.trans (card_near_le_k m (n - 1) (sRank x hS i))
  have hterm (i j : ι) : F i j ≤
      (if i ≠ j then ‖G i j‖ ^ 2 else 0) +
        (if C i j then 2 * δ else 0) := by
    change (if C i j then wfun (x i - x j) else 0) ≤
      (if i ≠ j then ‖G i j‖ ^ 2 else 0) + (if C i j then 2 * δ else 0)
    by_cases hc : C i j
    · simp only [if_pos hc, if_pos hc.1]
      exact sub_le_iff_le_add.mp (wfun_sub_le_norm_sq (hclose i j hc.1))
    · simp only [if_neg hc, add_zero]
      split_ifs <;> positivity
  have hcount (i : ι) :
      (∑ j, if C i j then 2 * δ else 0) ≤ 4 * ((n - 1 : ℕ) : ℝ) * δ := by
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    have hc : ((univ.filter (C i)).card : ℝ) ≤ 2 * ((n - 1 : ℕ) : ℝ) := by
      exact_mod_cast hnear i
    have h2δ : (0 : ℝ) ≤ 2 * δ := mul_nonneg (by norm_num) hδ
    have h := mul_le_mul_of_nonneg_right hc h2δ
    nlinarith only [h]
  rw [hsum]
  calc
    (∑ i, ∑ j, F i j) ≤ ∑ i, ∑ j,
        ((if i ≠ j then ‖G i j‖ ^ 2 else 0) +
          (if C i j then 2 * δ else 0)) :=
      sum_le_sum (fun i _ => sum_le_sum (fun j _ => hterm i j))
    _ = offDiagSqOn G univ + ∑ i, ∑ j,
        (if C i j then 2 * δ else 0) := by
      simp only [sum_add_distrib, offDiagSqOn, ne_eq, ite_not]
    _ ≤ offDiagSqOn G univ + ∑ _i : ι, 4 * ((n - 1 : ℕ) : ℝ) * δ :=
      add_le_add le_rfl (sum_le_sum (fun i _ => hcount i))
    _ = offDiagSqOn G univ + 4 * ((n - 1 : ℕ) : ℝ) * δ * m := by
      rw [sum_const, card_univ, hcard, nsmul_eq_mul]
      ring
theorem pressure_le_n {n : ℕ} {x : ι → ℝ} {m : ℕ}
    (hm : n ≤ m) (hS : (univ.image x).card = m)
    (W : WCert n) (hb : ∀ r, 0 ≤ W.b r) {R : ℝ}
    (hspan : ∀ i j, x i - x j ≤ R) :
    blkPress W.b x univ ≤ W.B * R := by
  classical
  have hmem (k : ℕ) (hk : k < m) : sortedOn x univ k ∈ univ.image x := by
    rw [sortedOn_eq hS, sortedExt_of_lt _ hk]
    exact Finset.orderEmbOfFin_mem _ hS _
  unfold blkPress
  rw [hS]
  calc
    (∑ r : Fin (n - 1), W.b r *
        (sortedOn x univ (m - (n - 1) + r) - sortedOn x univ r))
        ≤ ∑ r : Fin (n - 1), W.b r * R := by
      apply sum_le_sum
      intro r _
      have hr := r.isLt
      obtain ⟨i, _, hi⟩ := mem_image.mp (hmem (m - (n - 1) + r) (by omega))
      obtain ⟨j, _, hj⟩ := mem_image.mp (hmem r (by omega))
      apply mul_le_mul_of_nonneg_left _ (hb r)
      rw [← hi, ← hj]
      exact hspan i j
    _ = W.B * R := by rw [← sum_mul]; rfl
theorem remainder_bound_n {n : ℕ} (hn : 2 ≤ n) {x : ι → ℝ} (hx : Function.Injective x)
    {G : Matrix ι ι ℂ} (hG : G.IsHermitian) {c : ℝ} (hc : 0 ≤ c)
    (W : WCert n) (hW : W.Adm)
    (hCert : ∀ g : Fin (n - 1) → ℝ, (∀ i, 0 ≤ g i) → c ≤ Fw W g)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hclose : ∀ i j, i ≠ j → ‖G i j - (kfun (x i - x j) : ℂ)‖ ≤ δ)
    (hcap : ∀ i, hG.eigenvalues i ≤ 2)
    {R : ℝ} (hR : 0 ≤ R) (hspan : ∀ i j, x i - x j ≤ R) :
    (c - 4 * ((n - 1 : ℕ) : ℝ) * δ) * (Fintype.card ι : ℝ) - W.B * R
      - ((n - 1 : ℕ) : ℝ) * c ≤ defect hG := by
  classical
  set m := Fintype.card ι with hmdef
  have hcard : Fintype.card ι = m := rfl
  have hS : (univ.image x).card = m := by
    rw [card_image_of_injective _ hx, card_univ, hcard]
  have hB : 0 ≤ W.B := WCert.B_nonneg hW
  have hk : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n)]; norm_num
  have hk0 : (0 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  by_cases hm : n ≤ m
  · have he := block_energy_band hn W hW hCert hm x hx hS
    have hb := band_close_n n hx hS hcard G hδ hclose
    have hp := pressure_le_n hm hS W hW.b_nonneg hspan
    have hd := Opeth.AMSparseDefect.offdiag_le_defect_of_spectrum_le_two hG hcap
    rw [← hk] at he
    change (c - 4 * ((n - 1 : ℕ) : ℝ) * δ) * (m : ℝ) - W.B * R - ((n - 1 : ℕ) : ℝ) * c ≤ defect hG
    nlinarith only [he, hb, hp, hd]
  · have hmk : m ≤ n - 1 := by omega
    have hmk' : (m : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast hmk
    have hcm := mul_le_mul_of_nonneg_left hmk' hc
    have hbr : 0 ≤ W.B * R := mul_nonneg hB hR
    have hdm : 0 ≤ 4 * ((n - 1 : ℕ) : ℝ) * δ * (m : ℝ) := by positivity
    have hd := Opeth.AMSparseDefect.defect_nonneg hG
    change (c - 4 * ((n - 1 : ℕ) : ℝ) * δ) * (m : ℝ) - W.B * R - ((n - 1 : ℕ) : ℝ) * c ≤ defect hG
    nlinarith only [hcm, hbr, hdm, hd]
theorem block_remainder_bound_n {n : ℕ} (hn : 2 ≤ n) {x : ι → ℝ} (hx : Function.Injective x)
    {G : Matrix ι ι ℂ} (hG : G.IsHermitian) {c : ℝ} (hc : 0 ≤ c)
    (W : WCert n) (hW : W.Adm)
    (hCert : ∀ g : Fin (n - 1) → ℝ, (∀ i, 0 ≤ g i) → c ≤ Fw W g)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hclose : ∀ i j, i ≠ j → ‖G i j - (kfun (x i - x j) : ℂ)‖ ≤ δ)
    (B : Finset ι)
    (hcap : ∀ i, (hG.submatrix (Subtype.val : B → ι)).eigenvalues i ≤ 2)
    {R : ℝ} (hR : 0 ≤ R) (hspan : ∀ i j, x i - x j ≤ R) :
    (c - 4 * ((n - 1 : ℕ) : ℝ) * δ) * (B.card : ℝ) - W.B * R
      - ((n - 1 : ℕ) : ℝ) * c ≤ blockDefect hG B := by
  classical
  have hxB : Function.Injective (fun i : B => x i) := fun i j h =>
    Subtype.ext (hx h)
  have hcloseB : ∀ i j : B, i ≠ j →
      ‖G.submatrix (Subtype.val : B → ι) (Subtype.val : B → ι) i j -
        (kfun (x i - x j) : ℂ)‖ ≤ δ := fun i j hij =>
    hclose i j (fun h => hij (Subtype.ext h))
  have h := remainder_bound_n hn hxB (hG.submatrix (Subtype.val : B → ι)) hc W hW hCert
    hδ hcloseB hcap hR (fun i j => hspan i j)
  simpa only [Fintype.card_coe, blockDefect] using h
end Sparse
section Matching
open Meshuggah.Gram
variable {ι : Type} [Fintype ι] [DecidableEq ι]
theorem matching_defect_bound_n {n : ℕ} (hn : 2 ≤ n) {x : ι → ℝ} (hx : Function.Injective x)
    {G : Matrix ι ι ℂ} (hG : G.IsHermitian) {c : ℝ}
    (hc : 0 ≤ c) (hcPair : c ≤ 1 / 64)
    (W : WCert n) (hW : W.Adm)
    (hCert : ∀ g : Fin (n - 1) → ℝ, (∀ i, 0 ≤ g i) → c ≤ Fw W g)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hclose : ∀ i j, i ≠ j →
      ‖G i j - (kfun (x i - x j) : ℂ)‖ ≤ δ)
    (hcap : ∀ S : Finset ι,
      (∀ i j : S, i ≠ j → 17 / 20 ≤ |x i - x j|) →
      ∀ k : S, (hG.submatrix (Subtype.val : S → ι)).eigenvalues k ≤ 2)
    {R : ℝ} (hR : 0 ≤ R) (hspan : ∀ i j, x i - x j ≤ R) :
    (c - 4 * ((n - 1 : ℕ) : ℝ) * δ) * (Fintype.card ι : ℝ) - W.B * R
      - ((n - 1 : ℕ) : ℝ) * c ≤ defect hG := by
  classical
  set k : ℝ := ((n - 1 : ℕ) : ℝ) with hkdef
  have hk1 : (1 : ℝ) ≤ k := by
    rw [hkdef]; exact_mod_cast (by omega : 1 ≤ n - 1)
  obtain ⟨σ, hσ, hσsep⟩ := exists_maximal_matching x (17 / 20)
  let S : Option (Sym2 ι) → Finset ι :=
    fun z => univ.filter (fun i => matchLabel σ i = z)
  have hpinch : (∑ z, blockDefect hG (S z)) ≤ defect hG :=
    pinching_partition hG (Option (Sym2 ι)) (matchLabel σ)
  have hblock (z : Option (Sym2 ι)) :
      (c - 4 * k * δ) * ((S z).card : ℝ) -
        (if z = none then W.B * R + k * c else 0) ≤ blockDefect hG (S z) := by
    cases z with
    | none =>
      rw [if_pos rfl]
      have hfixed (i : S none) : σ i = i :=
        matchLabel_eq_none.mp ((mem_filter.mp i.property).2)
      have hsep : ∀ i j : S none, i ≠ j → 17 / 20 ≤ |x i - x j| := by
        intro i j hij
        exact hσsep i j (hfixed i) (hfixed j)
          (fun h => hij (Subtype.ext h))
      have hb := block_remainder_bound_n hn hx hG hc W hW hCert
        hδ hclose (S none) (hcap (S none) hsep) hR hspan
      linarith only [hb]
    | some z =>
      rw [if_neg (Option.some_ne_none z), sub_zero]
      by_cases hne : (S (some z)).Nonempty
      · obtain ⟨i, hi⟩ := hne
        have hiLabel : matchLabel σ i = some z := (mem_filter.mp hi).2
        obtain ⟨hiMove, hiPair⟩ := matchLabel_eq_some.mp hiLabel
        subst z
        have hpair : S (some s(i, σ i)) = {i, σ i} := by
          ext l
          change l ∈ univ.filter (fun j => matchLabel σ j = some s(i, σ i)) ↔
            l ∈ ({i, σ i} : Finset ι)
          simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
          constructor
          · exact eq_or_eq_of_matchLabel
          · intro hl
            rcases hl with rfl | rfl
            · exact matchLabel_eq_some.mpr ⟨hiMove, rfl⟩
            · exact matchLabel_partner hσ.invol hiMove
        have hij : i ≠ σ i := fun h => hiMove h.symm
        have hb := Opeth.AMMatching.close_pair_block_bound hG hcPair hδ hclose hij
          (hσ.close i hiMove).le
        rw [hpair]
        have hcard : ({i, σ i} : Finset ι).card = 2 := by simp [hij]
        rw [hcard]
        have hkδ : δ ≤ k * δ := le_mul_of_one_le_left hδ hk1
        norm_num only [Nat.cast_ofNat]
        linarith only [hb, hδ, hkδ]
      · have hempty : S (some z) = ∅ := not_nonempty_iff_eq_empty.mp hne
        rw [hempty, card_empty, Nat.cast_zero, mul_zero]
        exact blockDefect_nonneg hG ∅
  have hcardsNat : (∑ z : Option (Sym2 ι), (S z).card) = Fintype.card ι := by
    simpa only [S, mem_univ, filter_true, card_univ] using
      (sum_card_fiberwise_eq_card_filter (univ : Finset ι)
        (univ : Finset (Option (Sym2 ι))) (matchLabel σ))
  have hcards : (∑ z : Option (Sym2 ι), ((S z).card : ℝ)) =
      (Fintype.card ι : ℝ) := by
    exact_mod_cast hcardsNat
  have hcharge : (∑ z : Option (Sym2 ι),
      if z = none then W.B * R + k * c else 0) = W.B * R + k * c := by
    simp
  calc
    (c - 4 * k * δ) * (Fintype.card ι : ℝ) - W.B * R - k * c =
        ∑ z : Option (Sym2 ι), ((c - 4 * k * δ) * ((S z).card : ℝ) -
          (if z = none then W.B * R + k * c else 0)) := by
      rw [sum_sub_distrib, ← mul_sum, hcards, hcharge]
      ring
    _ ≤ ∑ z, blockDefect hG (S z) := sum_le_sum (fun z _ => hblock z)
    _ ≤ defect hG := hpinch
end Matching
end OpethN
end
noncomputable section
open Filter Topology
open Zeta23 Zeta23.ZeroSide Zeta23.ThmD Zeta23Ext.Bridge
namespace OpethN.Counting
open Classical
def ActualDefectEstimate (Z : ZeroConfig) (n : ℕ) (c B : ℝ) : Prop :=
  ∀ δ > (0 : ℝ), ∀ᶠ T in atTop,
    (c - 4 * ((n - 1 : ℕ) : ℝ) * δ) * ((retained Z (mtParams T) T).card : ℝ) -
        B * spanOf (xret Z (mtParams T) T) Finset.univ - ((n - 1 : ℕ) : ℝ) * c
      ≤ Dcirc Z (mtParams T) T
theorem defect_to_dyadic (Z : ZeroConfig) (H : PaperInputs Z) {n : ℕ} (hn : 2 ≤ n)
    {c B : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (hB : 0 ≤ B)
    (hdef : ActualDefectEstimate Z n c B) :
    ∀ ε > (0 : ℝ), ∀ᶠ T in atTop,
      ((6720624204097848265758095693230992450442 / 10000000000000000000000000000000000000000 - B) / (1 - c) - ε) * (Z.N T (2 * T) : ℝ)
        ≤ (Z.N0s T (2 * T) : ℝ) := by
  intro ε hε
  set k : ℝ := ((n - 1 : ℕ) : ℝ) with hkdef
  have hk1 : (1 : ℝ) ≤ k := by
    rw [hkdef]; exact_mod_cast (by omega : 1 ≤ n - 1)
  have hk0 : 0 < k := by linarith
  have hmu : 0 < 1 - c := sub_pos.mpr hc1
  set C : ℝ := 4 * k + 2 + c + B with hCdef
  have hC : 0 < C := by
    dsimp [C]
    linarith
  set δ : ℝ := min (c / (8 * k)) ((1 - c) * ε / C) with hδdef
  have hδ : 0 < δ := by
    dsimp [δ]
    exact lt_min (div_pos hc0 (by positivity)) (div_pos (mul_pos hmu hε) hC)
  have hδcap : δ ≤ c / (8 * k) := min_le_left _ _
  have hδeps : δ ≤ (1 - c) * ε / C := min_le_right _ _
  have hbudget : C * δ ≤ (1 - c) * ε := by
    have h := (le_div_iff₀ hC).mp hδeps
    linarith only [h]
  have hcoef : 0 ≤ c - 4 * k * δ := by
    have h := (le_div_iff₀ (by positivity : (0 : ℝ) < 8 * k)).mp hδcap
    nlinarith only [h, hc0]
  filter_upwards [hdef δ hδ, deleted_strips Z H δ hδ,
    span_retained_le Z H δ hδ, tail_passage Z H (eventually_h7 Z) δ hδ,
    (Zeta23.Assembly.tendsto_N_atTop Z H.RvM).eventually_ge_atTop (k * c / δ)]
    with T hd hstrip hspan htail hNlarge
  set N : ℝ := (Z.N T (2 * T) : ℝ)
  set n0 : ℝ := (Z.N0s T (2 * T) : ℝ)
  set m : ℝ := ((retained Z (mtParams T) T).card : ℝ)
  set R : ℝ := spanOf (xret Z (mtParams T) T) Finset.univ
  set D : ℝ := Dcirc Z (mtParams T) T
  change (c - 4 * k * δ) * m - B * R - k * c ≤ D at hd
  change n0 - δ * N ≤ m at hstrip
  change R ≤ (1 + δ) * N at hspan
  change (AMW.HW - δ) * N + D ≤ n0 at htail
  change k * c / δ ≤ N at hNlarge
  have hN0 : 0 ≤ N := Nat.cast_nonneg _
  have hn0N : n0 ≤ N := by
    have h := (Z.trivial_chain T (2 * T)).1.trans
      ((Z.trivial_chain T (2 * T)).2.1.trans (Z.trivial_chain T (2 * T)).2.2.1)
    change (Z.N0s T (2 * T) : ℝ) ≤ (Z.N T (2 * T) : ℝ)
    exact_mod_cast h
  have hn := mul_le_mul_of_nonneg_left hstrip hcoef
  have hR := mul_le_mul_of_nonneg_left hspan hB
  have herr := mul_le_mul_of_nonneg_left hn0N
    (show 0 ≤ 4 * k * δ by positivity)
  have hδ2N : 0 ≤ 4 * k * δ * δ * N := by positivity
  have hD : c * n0 - B * N - (4 * k + c + B) * δ * N - k * c ≤ D := by
    nlinarith only [hd, hn, hR, herr, hδ2N]
  have hend : k * c ≤ δ * N := by
    have h := (div_le_iff₀ hδ).mp hNlarge
    nlinarith only [h]
  have hHW : (6720624204097848265758095693230992450442 / 10000000000000000000000000000000000000000 : ℝ) * N ≤ AMW.HW * N := by
    have h : (6720624204097848265758095693230992450442 / 10000000000000000000000000000000000000000 : ℝ) ≤ AMW.HW := by
      calc
        _ = (6720624204097848265758095693230992450442 / 10 ^ 40 : ℝ) := by norm_num
        _ ≤ AMW.HW := AMW.HW_ge
    exact mul_le_mul_of_nonneg_right h hN0
  have hmain : ((6720624204097848265758095693230992450442 / 10000000000000000000000000000000000000000 : ℝ) - B - C * δ) * N ≤ (1 - c) * n0 := by
    dsimp [C]
    nlinarith only [hD, htail, hend, hHW]
  have hid : (1 - c) * ((6720624204097848265758095693230992450442 / 10000000000000000000000000000000000000000 - B) / (1 - c)) = 6720624204097848265758095693230992450442 / 10000000000000000000000000000000000000000 - B := by
    field_simp
  have hcoeff : (1 - c) * ((6720624204097848265758095693230992450442 / 10000000000000000000000000000000000000000 - B) / (1 - c) - ε) ≤
      (6720624204097848265758095693230992450442 / 10000000000000000000000000000000000000000 : ℝ) - B - C * δ := by
    rw [mul_sub, hid]
    linarith only [hbudget]
  have hscaled : (1 - c) * (((6720624204097848265758095693230992450442 / 10000000000000000000000000000000000000000 - B) / (1 - c) - ε) * N) ≤ (1 - c) * n0 := by
    calc
      _ = ((1 - c) * ((6720624204097848265758095693230992450442 / 10000000000000000000000000000000000000000 - B) / (1 - c) - ε)) * N := by ring
      _ ≤ ((6720624204097848265758095693230992450442 / 10000000000000000000000000000000000000000 : ℝ) - B - C * δ) * N :=
        mul_le_mul_of_nonneg_right hcoeff hN0
      _ ≤ _ := hmain
  exact le_of_mul_le_mul_left hscaled hmu
end OpethN.Counting
end
noncomputable section
open Filter Topology Zeta23
open Zeta23Ext.Bridge Zeta23Ext.BridgeW
open scoped BigOperators
namespace OpethN.ActualDefect
open Classical
theorem actual_defect_estimate (Z : ZeroConfig) {n : ℕ} (hn : 2 ≤ n) (W : WCert n)
    (hW : W.Adm) {c B : ℝ} (hc0 : 0 ≤ c) (hc64 : c ≤ 1 / 64) (hB : W.B = B)
    (hCert : ∀ g : Fin (n - 1) → ℝ, (∀ i, 0 ≤ g i) → c ≤ Fw W g) :
    OpethN.Counting.ActualDefectEstimate Z n c B := by
  intro δ hδ
  filter_upwards [Opeth.AMUniformKernel.kernel_limit_uniform Z δ hδ,
    Opeth.AMSeparatedSpectrum.eventually_principal_eigenvalues_le_two Z,
    eventually_L_pos] with T hclose hcap hL
  have hx := xret_injective Z (mtParams T) T hL
  have hspan : ∀ i j : retained Z (mtParams T) T,
      xret Z (mtParams T) T i - xret Z (mtParams T) T j ≤
        spanOf (xret Z (mtParams T) T) Finset.univ := by
    intro i j
    exact (le_abs_self _).trans
      (abs_sub_le_spanOf (xret Z (mtParams T) T)
        (Finset.mem_univ i) (Finset.mem_univ j))
  have h := OpethN.matching_defect_bound_n hn hx
    (gram_isHermitian Z (mtParams T) T) hc0 hc64
    W hW hCert hδ.le (fun i j _ => hclose i j) hcap
    (spanOf_nonneg (xret Z (mtParams T) T) Finset.univ) hspan
  simpa only [Fintype.card_coe, hB, Dcirc] using h
theorem actual_dyadic {n : ℕ} (hn : 2 ≤ n) (W : WCert n) (hW : W.Adm) {c B : ℝ}
    (hc0 : 0 < c) (hc64 : c ≤ 1 / 64) (hB : W.B = B)
    (hCert : ∀ g : Fin (n - 1) → ℝ, (∀ i, 0 ≤ g i) → c ≤ Fw W g) :
    ∀ ε > (0 : ℝ), ∃ T₀ : ℝ, ∀ T ≥ T₀,
      ((6720624204097848265758095693230992450442 / 10000000000000000000000000000000000000000 - B) / (1 - c) - ε) * (Zeta23.Ncount T (2 * T) : ℝ) ≤
        Zeta23.N0simple T (2 * T) := by
  have hB0 : 0 ≤ B := hB ▸ WCert.B_nonneg hW
  have hdef := actual_defect_estimate zetaZeroConfig hn W hW hc0.le hc64 hB hCert
  intro ε hε
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp
    (OpethN.Counting.defect_to_dyadic zetaZeroConfig paperInputs_zeta hn hc0
      (by linarith) hB0 hdef ε hε)
  refine ⟨T₀, fun T hT => ?_⟩
  have hs : ((6720624204097848265758095693230992450442 / 10000000000000000000000000000000000000000 - B) / (1 - c) - ε) * (Zeta23.Ncount T (2 * T) : ℝ) ≤
      (Zeta23.N0simple T (2 * T) : ℝ) := by
    simpa only [zetaZeroConfig_N, zetaZeroConfig_N0s] using hT₀ T hT
  exact hs
end OpethN.ActualDefect
end
section
/-
Copyright (c) 2026 R. Arun Chandru. Released under Apache-2.0.
R. Arun Chandru; arun.chandru@gmail.com

Concrete composition of the attributed published AM certificate and the
new same-operator full-defect transfer. Imported third-party copyright and
license notices remain applicable. No local-certificate, matrix-bound,
or defect-estimate hypothesis is left in the conclusions below.


-/
noncomputable section
open Zeta23
open Zeta23Ext.BridgeW

namespace Opeth.AMFinal
theorem actual_dyadic :
    ∀ ε > (0 : ℝ), ∃ T₀ : ℝ, ∀ T ≥ T₀,
      ((427087268273684578806621164366783516828288 / 634000487577729869848042199009857177734375 : ℝ) - ε) * (Zeta23.Ncount T (2 * T) : ℝ) ≤
        Zeta23.N0simple T (2 * T) := by
  have h := OpethN.ActualDefect.actual_dyadic (by norm_num : 2 ≤ 10) RiemannFail.W10 RiemannFail.W10_adm
    (by norm_num : (0 : ℝ) < 78636809221179049927741289138 / 8388608000000000000000000000000) (by norm_num) RiemannFail.W10_B (RiemannFail.cert_AM)
  have e : ((6720624204097848265758095693230992450442 / 10000000000000000000000000000000000000000 - (39749953632045763158303834112 : ℝ) / 8388608000000000000000000000000) / (1 - (78636809221179049927741289138 : ℝ) / 8388608000000000000000000000000))
      = 427087268273684578806621164366783516828288 / 634000487577729869848042199009857177734375 := by norm_num
  simpa only [e] using h
end Opeth.AMFinal
end
end

#print axioms Opeth.AMFinal.actual_dyadic
