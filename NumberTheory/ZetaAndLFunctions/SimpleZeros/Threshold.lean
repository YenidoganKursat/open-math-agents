import Mathlib

-- Copyright 2026 The Formal Conjectures Authors. Apache-2.0.
-- Definitions from FormalConjectures/Paper/RiemannZetaZeros.lean and
-- FormalConjecturesForMathlib/NumberTheory/RiemannZetaZeros.lean at
-- 9097e2f90e66d2f6244209cb1c07f7120d17ec53, restricted to the needed definitions.
namespace Complex

noncomputable def zeroCountOn (f : ℂ → ℂ) (S : Set ℂ) : ℕ :=
  ∑ᶠ s ∈ S, analyticOrderNatAt f s

end Complex

namespace ZetaZeros

/-- The nontrivial zeros of `f` (those in the critical strip `0 < re s < 1`) with imaginary part
in `(T₁, T₂]`. -/
def nontrivialZeros (f : ℂ → ℂ) (T₁ T₂ : ℝ) : Set ℂ :=
  {s | f s = 0 ∧ 0 < s.re ∧ s.re < 1 ∧ T₁ < s.im ∧ s.im ≤ T₂}

/-- `N(T₁, T₂)`: the nontrivial zeros of `f` with imaginary part in `(T₁, T₂]`, counted with
multiplicity. -/
noncomputable def N (f : ℂ → ℂ) (T₁ T₂ : ℝ) : ℕ :=
  Complex.zeroCountOn f (nontrivialZeros f T₁ T₂)

/-- `N_d(T₁, T₂)`: the number of distinct nontrivial zeros of `f` with imaginary part in
`(T₁, T₂]`. -/
noncomputable def Nd (f : ℂ → ℂ) (T₁ T₂ : ℝ) : ℕ := (nontrivialZeros f T₁ T₂).ncard

/-- `Ns(T₁, T₂)`: the number of simple zeros of `f` on the critical line with imaginary part in
`(T₁, T₂]`. -/
noncomputable def Ns (f : ℂ → ℂ) (T₁ T₂ : ℝ) : ℕ :=
  {s ∈ nontrivialZeros f T₁ T₂ | s.re = 1 / 2 ∧ analyticOrderAt f s = 1}.ncard

/-- The Montgomery–Taylor constant `c_MT = √2 tan(1/√2) / (1 + tan(1/√2)/√2)`, so that
`c_MT⁻¹ = 1/2 + cot(1/√2)/√2 = 1.3274…`. -/
noncomputable def montgomeryTaylorConst : ℝ := √2 * (1 / √2).tan / (1 + (1 / √2).tan / √2)

end ZetaZeros

-- SPDX-License-Identifier: Apache-2.0
-- Copyright 2026 Guillaume Baud and the Left to Solve contributors.
-- Adapted from https://github.com/lefttosolve2/open-math-agents/tree/25819cc3c45f622f677773c564da0d9889a7be3a
-- Trigonometric bound from proofs/riemannZeta.simple_prop_lt.R2.H2.R1.H1.lean.
-- Retain the estimate and specialize it to the rational lower bound.
namespace NumberTheory.ZetaAndLFunctions.SimpleZeros

open ZetaZeros

private lemma nonneg_of_deriv_nonneg {f f' : ℝ → ℝ}
    (hderiv : ∀ t : ℝ, HasDerivAt f (f' t) t)
    (hf0 : 0 ≤ f 0)
    (hf' : ∀ t : ℝ, 0 ≤ t → 0 ≤ f' t) :
    ∀ t : ℝ, 0 ≤ t → 0 ≤ f t := by
  have hmono : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t _ => (hderiv t).continuousAt.continuousWithinAt)
      (fun t _ => (hderiv t).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [(hderiv t).deriv]
        exact hf' t (le_of_lt (by simpa [interior_Ici] using ht)))
  intro t ht
  exact hf0.trans (hmono (Set.mem_Ici.mpr (le_refl 0)) (Set.mem_Ici.mpr ht) ht)

private lemma sin_le_id (t : ℝ) (ht : 0 ≤ t) : Real.sin t ≤ t := by
  have h := nonneg_of_deriv_nonneg
    (f := fun u => u - Real.sin u)
    (f' := fun u => 1 - Real.cos u)
    (fun u => (hasDerivAt_id u).sub (Real.hasDerivAt_sin u))
    (by norm_num)
    (fun u _ => by linarith [Real.cos_le_one u])
    t ht
  linarith

private lemma one_sub_sq_div_two_le_cos (t : ℝ) (ht : 0 ≤ t) :
    1 - t ^ 2 / 2 ≤ Real.cos t := by
  have h := nonneg_of_deriv_nonneg
    (f := fun u => Real.cos u - (1 - u ^ 2 / 2))
    (f' := fun u => u - Real.sin u)
    (fun u => by
      have h1 := Real.hasDerivAt_cos u
      have h2 : HasDerivAt (fun x : ℝ => 1 - x ^ 2 / 2) (-u) u :=
        ((hasDerivAt_const u (1 : ℝ)).sub ((hasDerivAt_pow 2 u).div_const 2)).congr_deriv
          (by norm_num; try ring)
      exact (h1.sub h2).congr_deriv (by ring))
    (by norm_num)
    (fun u hu => by linarith [sin_le_id u hu])
    t ht
  linarith

private lemma sub_cube_div_six_le_sin (t : ℝ) (ht : 0 ≤ t) :
    t - t ^ 3 / 6 ≤ Real.sin t := by
  have h := nonneg_of_deriv_nonneg
    (f := fun u => Real.sin u - (u - u ^ 3 / 6))
    (f' := fun u => Real.cos u - (1 - u ^ 2 / 2))
    (fun u => by
      have h1 := Real.hasDerivAt_sin u
      have h2 : HasDerivAt (fun x : ℝ => x - x ^ 3 / 6) (1 - u ^ 2 / 2) u :=
        ((hasDerivAt_id u).sub ((hasDerivAt_pow 3 u).div_const 6)).congr_deriv
          (by norm_num; ring)
      exact h1.sub h2)
    (by norm_num)
    (fun u hu => by linarith [one_sub_sq_div_two_le_cos u hu])
    t ht
  linarith

private lemma cos_le_taylor4 (t : ℝ) (ht : 0 ≤ t) :
    Real.cos t ≤ 1 - t ^ 2 / 2 + t ^ 4 / 24 := by
  have h := nonneg_of_deriv_nonneg
    (f := fun u => (1 - u ^ 2 / 2 + u ^ 4 / 24) - Real.cos u)
    (f' := fun u => Real.sin u - (u - u ^ 3 / 6))
    (fun u => by
      have h1 : HasDerivAt (fun x : ℝ => 1 - x ^ 2 / 2 + x ^ 4 / 24) (-u + u ^ 3 / 6) u :=
        (((hasDerivAt_const u (1 : ℝ)).sub ((hasDerivAt_pow 2 u).div_const 2)).add
          ((hasDerivAt_pow 4 u).div_const 24)).congr_deriv (by norm_num; ring)
      exact (h1.sub (Real.hasDerivAt_cos u)).congr_deriv (by ring))
    (by norm_num)
    (fun u hu => by linarith [sub_cube_div_six_le_sin u hu])
    t ht
  linarith

private lemma sin_le_taylor5 (t : ℝ) (ht : 0 ≤ t) :
    Real.sin t ≤ t - t ^ 3 / 6 + t ^ 5 / 120 := by
  have h := nonneg_of_deriv_nonneg
    (f := fun u => (u - u ^ 3 / 6 + u ^ 5 / 120) - Real.sin u)
    (f' := fun u => (1 - u ^ 2 / 2 + u ^ 4 / 24) - Real.cos u)
    (fun u => by
      have h1 : HasDerivAt (fun x : ℝ => x - x ^ 3 / 6 + x ^ 5 / 120)
          (1 - u ^ 2 / 2 + u ^ 4 / 24) u :=
        (((hasDerivAt_id u).sub ((hasDerivAt_pow 3 u).div_const 6)).add
          ((hasDerivAt_pow 5 u).div_const 120)).congr_deriv (by norm_num; ring)
      exact h1.sub (Real.hasDerivAt_sin u))
    (by norm_num)
    (fun u hu => by linarith [cos_le_taylor4 u hu])
    t ht
  linarith

private lemma taylor6_le_cos (t : ℝ) (ht : 0 ≤ t) :
    1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 ≤ Real.cos t := by
  have h := nonneg_of_deriv_nonneg
    (f := fun u => Real.cos u - (1 - u ^ 2 / 2 + u ^ 4 / 24 - u ^ 6 / 720))
    (f' := fun u => (u - u ^ 3 / 6 + u ^ 5 / 120) - Real.sin u)
    (fun u => by
      have h1 : HasDerivAt (fun x : ℝ => 1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720)
          (-u + u ^ 3 / 6 - u ^ 5 / 120) u :=
        ((((hasDerivAt_const u (1 : ℝ)).sub ((hasDerivAt_pow 2 u).div_const 2)).add
          ((hasDerivAt_pow 4 u).div_const 24)).sub
          ((hasDerivAt_pow 6 u).div_const 720)).congr_deriv (by norm_num; ring)
      exact ((Real.hasDerivAt_cos u).sub h1).congr_deriv (by ring))
    (by norm_num)
    (fun u hu => by linarith [sin_le_taylor5 u hu])
    t ht
  linarith

lemma montgomery_upper_bound :
    2 - montgomeryTaylorConst⁻¹ ≤ (3559 : ℝ) / 5292 := by
  set x : ℝ := 1 / √2 with hx_def
  have hs2_pos : 0 < √2 := Real.sqrt_pos.mpr (by norm_num)
  have hs2_sq : (√2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hx_pos : 0 < x := by positivity
  have hx_sq : x ^ 2 = 1 / 2 := by
    rw [hx_def, div_pow, one_pow, hs2_sq]
  have hx_lt_one : x < 1 := by
    rw [hx_def, div_lt_one hs2_pos]
    nlinarith
  have hsin_pos : 0 < Real.sin x :=
    Real.sin_pos_of_pos_of_lt_pi hx_pos (by linarith [Real.pi_gt_three])
  have hcos_lb : (4379 : ℝ) / 5760 ≤ Real.cos x := by
    have h6 := taylor6_le_cos x hx_pos.le
    have h4 : x ^ 4 = 1 / 4 := by
      calc x ^ 4 = (x ^ 2) ^ 2 := by ring
        _ = (1 / 2) ^ 2 := by rw [hx_sq]
        _ = 1 / 4 := by norm_num
    have h6p : x ^ 6 = 1 / 8 := by
      calc x ^ 6 = (x ^ 2) ^ 3 := by ring
        _ = (1 / 2) ^ 3 := by rw [hx_sq]
        _ = 1 / 8 := by norm_num
    linarith
  have hcos_pos : 0 < Real.cos x := by linarith
  have hsin_ub : Real.sin x ≤ (441 : ℝ) / 480 * x := by
    have h5 := sin_le_taylor5 x hx_pos.le
    have h3 : x ^ 3 = x * (1 / 2) := by
      calc x ^ 3 = x * x ^ 2 := by ring
        _ = x * (1 / 2) := by rw [hx_sq]
    have h5p : x ^ 5 = x * (1 / 4) := by
      calc x ^ 5 = x * (x ^ 2) ^ 2 := by ring
        _ = x * (1 / 2) ^ 2 := by rw [hx_sq]
        _ = x * (1 / 4) := by norm_num
    linarith
  have hratio : (4379 : ℝ) / 5292 ≤ x * Real.cos x / Real.sin x := by
    rw [le_div_iff₀ hsin_pos]
    nlinarith
  have hmt : montgomeryTaylorConst⁻¹ = 1 / 2 + x * Real.cos x / Real.sin x := by
    unfold montgomeryTaylorConst
    rw [← hx_def, Real.tan_eq_sin_div_cos, inv_div]
    have hs2_ne : √2 ≠ 0 := hs2_pos.ne'
    have hsin_ne : Real.sin x ≠ 0 := hsin_pos.ne'
    have hcos_ne : Real.cos x ≠ 0 := hcos_pos.ne'
    have hmul : x * √2 = 1 := by
      rw [hx_def]
      field_simp
    field_simp
    rw [hs2_sq]
    have hmul' : Real.cos x * (√2 * 2) = 2 * (Real.cos x * 2 * x) := by
      have : √2 = 2 * x := by
        rw [hx_def]
        field_simp
        linarith [hs2_sq]
      rw [this]; ring
    linarith
  linarith

theorem strict_threshold :
    2 - montgomeryTaylorConst⁻¹ < (673 : ℝ) / 1000 :=
  montgomery_upper_bound.trans_lt (by norm_num)

end NumberTheory.ZetaAndLFunctions.SimpleZeros
