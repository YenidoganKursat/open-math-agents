import OMAReductions.R_mo_311650_R1
import Mathlib

/-!
# The extra factor in the primorial criterion

Credit: @YenidoganKursat. The parent reduction is due to @JinhyeokYun.
The choice of weighted estimates also draws on Robin1984 by @kimihiro64
and its Lean port by @ChironTheCentaur.
The analytic inputs follow the approach of J.-L. Nicolas, Small values of
the Euler function and the Riemann hypothesis. The finite range is separated
so that it can be verified by integer arithmetic.

For x at least 10000 the even powers already contribute psi(sqrt x) to
psi(t) - theta(t) for every t greater than x. Integrating this constant
lower bound gives a margin of 3 sqrt(x) / (5 x log x). The error allowed
in the third hypothesis spends at most one sixth of that margin.
The excess covers both the elementary error 4/x and log(1 + 1/x).
-/

namespace OMA.R_mo_311650_R1_H1_R1

open Real Finset MeasureTheory Filter
open Set (Ici Ioi)
open scoped Topology

/-- Finite verification uses two exact products and the last prime. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 3 ≤ p → p ≤ 10000 →
    let D := ∏ q ∈ p.primesLE, q
    let Q := ∏ q ∈ p.primesLE, (q - 1)
    exp eulerMascheroniConstant * log (log (D : ℝ)) * ((Q : ℝ) / D) *
      (1 + 1 / (p : ℝ)) < 1

/-- Unconditional upper estimate for the logarithm of the Nicolas product. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 10000 ≤ (p : ℝ) →
    let D := ∏ q ∈ p.primesLE, q
    let Q := ∏ q ∈ p.primesLE, (q - 1)
    let F := exp eulerMascheroniConstant * log (log (D : ℝ)) * ((Q : ℝ) / D)
    let w := fun t : ℝ => (log t + 1) / (t * log t) ^ 2
    IntegrableOn (fun t => (Chebyshev.theta t - t) * w t) (Ioi (p : ℝ)) ∧
      log F ≤ (∫ t in Ioi (p : ℝ), (Chebyshev.theta t - t) * w t) + 4 / (p : ℝ)

/-- One-sided weighted estimate for the Chebyshev psi error under RH. -/
def H3 : Prop :=
  RiemannHypothesis → ∀ x : ℝ, 10000 ≤ x →
    let w := fun t : ℝ => (log t + 1) / (t * log t) ^ 2
    IntegrableOn (fun t => (Chebyshev.psi t - t) * w t) (Ioi x) ∧
      (∫ t in Ioi x, (Chebyshev.psi t - t) * w t) ≤ 1 / 10 * √x / (x * log x)

/-- The classical converse only needs one offending prime cutoff if RH fails. -/
def H4 : Prop :=
  ¬ RiemannHypothesis → ∃ p : ℕ, p.Prime ∧ 3 ≤ p ∧
    let D := ∏ q ∈ p.primesLE, q
    let Q := ∏ q ∈ p.primesLE, (q - 1)
    1 ≤ exp eulerMascheroniConstant * log (log (D : ℝ)) * ((Q : ℝ) / D)

lemma log_line {u : ℝ} (hu : 0 < u) :
    log u < u / 100 + 4 := by
  have a := log_le_sub_one_of_pos (show 0 < u / 100 by positivity)
  rw [Real.log_div hu.ne' (by norm_num : (100 : ℝ) ≠ 0)] at a
  have b := Real.log_le_log (by norm_num : (0 : ℝ) < 100) (by norm_num : (100 : ℝ) ≤ 2^7)
  rw [Real.log_pow] at b
  norm_num at b
  linarith [Real.log_two_lt_d9]

lemma psi_lower {s : ℝ} (hs : 100 ≤ s) :
    (3/5 : ℝ) * s ≤ Chebyshev.psi s := by
  apply le_trans _ (Chebyshev.psi_ge' (by linarith : 0 ≤ s))
  nlinarith [log_line (u := s+2) (by linarith), Real.log_two_gt_d9]

/-- Every power contributing to ψ(√t) has its square among the
non-prime prime powers in ψ(t). -/
lemma even_powers {t : ℝ} (ht : 2 ≤ t) :
    Chebyshev.psi (√t) ≤ Chebyshev.psi t - Chebyshev.theta t := by
  let N := ⌊log (√t) / log 2⌋₊
  let M := ⌊log t / log 2⌋₊ + 2 * N
  rw [Chebyshev.psi_eq_sum_theta (Real.sqrt_nonneg t),
    Chebyshev.psi_eq_theta_add_sum_theta' ht (show ⌊log t / log 2⌋₊ ≤ M by unfold M; omega),
    add_sub_cancel_left]
  let s := Finset.Icc 1 N
  have sub : s.image (fun i => 2*i) ⊆ Finset.Icc 2 M := by
    intro j hj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
    obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hi
    exact Finset.mem_Icc.mpr (by unfold M; omega)
  apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg sub
    (f := fun j : ℕ => Chebyshev.theta (t ^ ((1 : ℝ) / j)))
    (fun j _ _ => Chebyshev.theta_nonneg _))
  rw [Finset.sum_image (by intro i _ j _ hij; dsimp at hij; omega : Set.InjOn (fun i : ℕ => 2*i) ↑s)]
  apply le_of_eq
  apply Finset.sum_congr rfl
  intro i hi
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by linarith : 0 ≤ t)]
  push_cast
  ring_nf

lemma weight_integral {x : ℝ} (hx : 1 < x) :
    let w := fun t : ℝ => (log t + 1) / (t * log t) ^ 2
    IntegrableOn w (Ioi x) ∧ (∫ t in Ioi x, w t) = 1 / (x * log x) := by
  intro w
  let g := fun t : ℝ => -(t * log t)⁻¹
  have hd : ∀ t ∈ Ici x, HasDerivAt g (w t) t := by
    intro t ht
    have hp : 1 < t := hx.trans_le ht
    have hl := log_pos hp
    have ht0 : 0 < t := by linarith
    have h := (((hasDerivAt_id' t).mul (hasDerivAt_log ht0.ne')).inv
      (mul_pos ht0 hl).ne').neg
    have hweight : w t = -(-(1 * log t + t * t⁻¹) / (t * log t) ^ 2) := by
      unfold w
      rw [one_mul, mul_inv_cancel₀ ht0.ne', neg_div, neg_neg]
    rw [hweight]
    exact h
  have hw : ∀ t ∈ Ioi x, 0 ≤ w t := by
    intro t ht
    have hl := log_pos (hx.trans ht)
    unfold w
    positivity
  have hlim : Tendsto g atTop (𝓝 0) := by
    have hl : Tendsto (fun t : ℝ => t * log t) atTop atTop :=
      tendsto_id.atTop_mul_atTop₀ tendsto_log_atTop
    simpa [g, Function.comp_def] using (tendsto_inv_atTop_zero.comp hl).neg
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hd hw hlim, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hd hw hlim]
  simp [g, one_div]

/- Integrate the pointwise prime-power contribution against the positive kernel. -/
set_option maxHeartbeats 1200000 in
lemma room {x : ℝ} (hx : 10000 ≤ x) :
    let w := fun t : ℝ => (log t + 1) / (t * log t) ^ 2
    IntegrableOn (fun t => (Chebyshev.theta t - t) * w t) (Ioi x) →
    IntegrableOn (fun t => (Chebyshev.psi t - t) * w t) (Ioi x) →
    (∫ t in Ioi x, (Chebyshev.theta t - t) * w t) +
      3 / 5 * √x / (x * log x) ≤ (∫ t in Ioi x, (Chebyshev.psi t - t) * w t) := by
  intro w ht hp
  have hx1 : 1 < x := by linarith
  have hs : (100 : ℝ) ≤ √x := by
    rw [Real.le_sqrt (by norm_num) (by linarith)]
    norm_num
    exact hx
  obtain ⟨hw, he⟩ := weight_integral hx1
  let b := 3 / 5 * √x
  have hi : IntegrableOn (fun t => b * w t) (Ioi x) := hw.const_mul _
  have hv : (∫ t in Ioi x, b * w t) = 3 / 5 * √x / (x * log x) := by
    rw [integral_const_mul, show (∫ t in Ioi x, w t) = _ from he, mul_one_div]
  rw [← hv, ← integral_add ht hi]
  apply setIntegral_mono_on (ht.add hi) hp measurableSet_Ioi
  intro t hxt
  have hxt' : x < t := hxt
  have hpos := Real.log_pos (hx1.trans hxt')
  have hwt : 0 ≤ w t := by unfold w; positivity
  have hb : b ≤ Chebyshev.psi t - Chebyshev.theta t :=
    (psi_lower hs).trans ((Chebyshev.psi_mono (Real.sqrt_le_sqrt hxt'.le)).trans
      (even_powers (by linarith)))
  change (Chebyshev.theta t - t) * w t + b * w t ≤ _
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (by linarith) hwt

/-- Relate the two finite products to a primorial indexed from zero. -/
lemma value_at_prime (k : ℕ) (hk : 2 ≤ k) :
    let p := Nat.nth Nat.Prime (k - 1)
    let P := ∏ i ∈ range k, Nat.nth Nat.Prime i
    let D := ∏ q ∈ p.primesLE, q
    let Q := ∏ q ∈ p.primesLE, (q - 1)
    exp eulerMascheroniConstant * log (log (D : ℝ)) * ((Q : ℝ) / D) =
      (P.totient : ℝ) / P * (exp eulerMascheroniConstant * log (log P)) := by
  intro p P D Q
  have pr (i : ℕ) : (Nat.nth Nat.Prime i).Prime :=
    Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i
  have inc := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have primes : p.primesLE = (range k).image (Nat.nth Nat.Prime) := by
    ext q
    simp only [Nat.mem_primesLE, mem_image, mem_range]
    constructor
    · rintro ⟨hqp,hq⟩
      have hi : Nat.count Nat.Prime q ≤ k-1 :=
        inc.le_iff_le.mp (by rw [Nat.nth_count hq]; exact hqp)
      exact ⟨_, by omega, Nat.nth_count hq⟩
    · rintro ⟨i,hi,rfl⟩
      exact ⟨inc.monotone (by omega : i ≤ k-1), pr i⟩
  have dp : D = P := by
    rw [show D = ∏ q ∈ p.primesLE, q from rfl, primes,
      prod_image (fun _ _ _ _ h => inc.injective h)]
  have fp : P.primeFactors = p.primesLE := by
    rw [← dp]
    unfold D
    rw [Nat.primeFactors_prod (fun q h => (Nat.mem_primesLE.mp h).2)]
  have hp : 0 < P := prod_pos (fun i _ => (pr i).pos)
  have prod : (Q : ℝ) / D = (P.totient : ℝ) / P := by
    calc
      _ = ∏ q ∈ p.primesLE, (1 - 1 / (q : ℝ)) := by
        unfold Q D
        rw [Nat.cast_prod, Nat.cast_prod, ← Finset.prod_div_distrib]
        apply Finset.prod_congr rfl
        intro i hi
        have h := (Nat.mem_primesLE.mp hi).2
        rw [Nat.cast_sub h.one_le, Nat.cast_one, sub_div,
          div_self (by exact_mod_cast h.ne_zero : (i : ℝ) ≠ 0)]
      _ = _ := by
        have h := congrArg (fun r : ℚ => (r : ℝ)) (Nat.totient_eq_mul_prod_factors P)
        push_cast at h
        rw [← fp]
        symm
        apply (div_eq_iff (by positivity : (P : ℝ) ≠ 0)).mpr
        simpa [mul_comm] using h
  rw [prod, dp, mul_comm]

set_option maxHeartbeats 800000 in
lemma large_margin (hθ : H2) (hψ : H3) (rh : RiemannHypothesis) (p : ℕ)
    (hp : p.Prime) (hx : 10000 ≤ (p : ℝ)) :
    let D := ∏ q ∈ p.primesLE, q
    let Q := ∏ q ∈ p.primesLE, (q - 1)
    exp eulerMascheroniConstant * log (log (D : ℝ)) * ((Q : ℝ) / D) *
      (1 + 1 / (p : ℝ)) < 1 := by
  intro D Q
  let F := exp eulerMascheroniConstant * log (log (D : ℝ)) * ((Q : ℝ) / D)
  let x := (p : ℝ)
  change 10000 ≤ x at hx
  have hx0 : 0 < x := by linarith
  have hlog : 0 < log x := log_pos (by linarith)
  have hs : (100 : ℝ) ≤ √x := by
    rw [Real.le_sqrt (by norm_num) hx0.le]
    norm_num
    exact hx
  have ht : log x < √x / 10 := by
    have q := log_line (u := √x) (by positivity)
    rw [Real.log_sqrt hx0.le] at q
    linarith
  have hlt : 4 / x + 1 / x + 1 / 10 * √x / (x * log x) <
      3 / 5 * √x / (x * log x) := by
    field_simp
    linarith
  have hg : 0 < 1 + 1 / x := by positivity
  change F * (1 + 1 / x) < 1
  by_cases hf : 0 < F
  · obtain ⟨htheta, hF⟩ := hθ p hp hx
    obtain ⟨hpsi, hb⟩ := hψ rh x hx
    have hd := room hx htheta hpsi
    apply (Real.log_neg_iff (mul_pos hf hg)).mp
    rw [Real.log_mul hf.ne' hg.ne']
    change log F ≤ _ at hF
    linarith only [hF, hb, hd, hlt, log_le_sub_one_of_pos hg]
  · exact lt_of_le_of_lt (mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hf) hg.le) zero_lt_one

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_311650_R1.H1 := by
  intro hsmall hθ hψ hconverse
  have inc := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  constructor
  · intro rh k hk
    let p := Nat.nth Nat.Prime (k - 1)
    have hp : p.Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _
    have lo : 3 ≤ p := by
      have h := inc (show 0 < k-1 by omega)
      rw [Nat.nth_prime_zero_eq_two] at h
      exact h
    let D := ∏ q ∈ p.primesLE, q
    let Q := ∏ q ∈ p.primesLE, (q - 1)
    have h : exp eulerMascheroniConstant * log (log (D : ℝ)) * ((Q : ℝ) / D) *
        (1 + 1 / (p : ℝ)) < 1 := by
      by_cases hle : p ≤ 10000
      · exact hsmall p hp lo hle
      · exact large_margin hθ hψ rh p hp (by exact_mod_cast le_of_not_ge hle)
    rw [show exp eulerMascheroniConstant * log (log (D : ℝ)) * ((Q : ℝ) / D) = _
        from value_at_prime k hk] at h
    convert h using 1
    unfold p
    ring
  · intro hall
    by_contra hn
    obtain ⟨p, hp, h3, he⟩ := hconverse hn
    let k := Nat.count Nat.Prime p + 1
    have hidx : Nat.nth Nat.Prime (k-1) = p := by simp [k, Nat.nth_count hp]
    have hk : 2 ≤ k := by
      have h : Nat.nth Nat.Prime 0 < Nat.nth Nat.Prime (k-1) := by
        rw [hidx, Nat.nth_prime_zero_eq_two]
        exact h3
      have := inc.lt_iff_lt.mp h
      omega
    have hv := value_at_prime k hk
    dsimp only at hv
    rw [hidx] at hv
    exact (not_lt_of_ge he) (hv.trans_lt (hall k hk))

end OMA.R_mo_311650_R1_H1_R1
