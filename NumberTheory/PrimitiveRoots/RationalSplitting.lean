/-
Copyright 2026 Skyler Niedzielski.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

-- Adapted from @markprizmic1-source/artin-lean at
-- 2d3fe54851211576235cba6c82e85b45a2ba8dda.
-- The prime-power and Abel estimates below adapt ERHReduction.lean.
-- Changes include a fixed bound on the prime support and the use
-- of two generators in the discriminant estimate.
module

public import Mathlib
public import FormalConjecturesProofs.Artin.ArtinERH
public import NumberTheory.PrimitiveRoots.Radicals
import all FormalConjecturesProofs.Artin.ERHReduction

/-! # Splitting estimates at a fixed denominator

Taking reciprocals does not change the order in a finite group. The
integer representative for 2/v depends on the sieve level. The bad
primes divide 2v for every level. We compare the Dedekind estimates at
levels k and one using that fixed set of primes and the two generators.
-/

@[expose] public section
open ArtinLayerA ArtinLayerB Complex Filter NumberField Topology
open scoped BigOperators Classical
namespace NumberTheory.PrimitiveRoots.Radicals
noncomputable section

/-- Use a direct equality of powers to avoid division in the residue ring. -/
def splits (v : ℤ) (k p : ℕ) : Prop :=
  p.Prime ∧ ¬((p:ℤ) ∣ 2 * v) ∧ k ∣ p-1 ∧
    (v:ZMod p)^((p-1)/k) = 2^((p-1)/k)

def splitPrimes (v : ℤ) (k x : ℕ) :=
  ((Finset.range x).filter fun p => splits v k p).card

/-- An integral representative at level P also works at every divisor of P. -/
theorem split_lift {v : ℤ} {k P : ℕ} (hP : 1 ≤ P) (hd : k ∣ P) (p : ℕ) :
    splitsInKummer (liftBase v P) k p ↔ splits v k p := by
  by_cases hp : p.Prime
  · let : Fact p.Prime := ⟨hp⟩
    unfold splitsInKummer splits
    rw [support hp]
    refine and_congr_right fun _ => and_congr_right fun h => and_congr_right fun hk => ?_
    have hv : (v : ZMod p) ≠ 0 := intCast_zmod_ne_zero_iff.mpr
      (fun hv => h (dvd_mul_of_dvd_right hv _))
    let m := (p-1)/k
    have eq : (v : ZMod p) ^ m * (liftBase v P : ZMod p) ^ m = (2 : ZMod p) ^ m := by
      rw [← mul_pow, ← Int.cast_mul, clear_fraction hP]
      push_cast
      rw [mul_pow]
      have one : (((v : ZMod p)^2)^P)^m = 1 := by
        obtain ⟨c,hc⟩ := hd
        rw [← pow_mul, hc, mul_right_comm, show k * m = p-1 from Nat.mul_div_cancel' hk, pow_mul,
          ZMod.pow_card_sub_one_eq_one (pow_ne_zero 2 hv), one_pow]
      rw [one, mul_one]
    change (liftBase v P : ZMod p)^m = 1 ↔ (v : ZMod p)^m = (2:ZMod p)^m
    rw [← eq]
    constructor
    · intro e; rw [e, mul_one]
    · intro e
      exact mul_left_cancel₀ (pow_ne_zero m hv) (e.symm.trans (mul_one _).symm)
  · simp [splitsInKummer, splits, hp]

theorem count_lift {v : ℤ} {k P : ℕ} (hP : 1 ≤ P) (hd : k ∣ P) (x : ℕ) :
    splitCount (liftBase v P) k x = splitPrimes v k x := by
  simp only [splitCount, splitPrimes, split_lift hP hd]

def avoids (v : ℤ) : Set ℕ :=
  {p | p.Prime ∧ ¬((p:ℤ) ∣ 2*v) ∧ ∀ q : ℕ, q.Prime → ¬splits v q p}

def primitive (v : ℤ) (x : ℕ) :=
  ((Finset.range x).filter fun p => p ∈ avoids v).card

def sifted (v : ℤ) (P x : ℕ) :=
  ((Finset.range x).filter fun p : ℕ =>
    p.Prime ∧ ¬((p:ℤ) ∣ 2*v) ∧ ∀ q ∈ P.primeFactors, ¬splits v q p).card

theorem inclusion_exclusion (v : ℤ) {P : ℕ} (hP : Squarefree P) (x : ℕ) :
    (sifted v P x : ℝ) =
      ∑ k ∈ P.divisors, (ArithmeticFunction.moebius k : ℝ) * (splitPrimes v k x : ℝ) := by
  have hpos : 1 ≤ P := Nat.pos_of_ne_zero hP.ne_zero
  have e : sifted v P x = siftedCount (liftBase v P) P x := by
    unfold sifted siftedCount
    congr 1
    apply Finset.filter_congr
    intro p _
    refine and_congr_right fun hp => ?_
    rw [support hp]
    apply and_congr_right
    intro _
    exact forall_congr' fun q => forall_congr' fun hq =>
      not_congr (split_lift hpos (Nat.dvd_of_mem_primeFactors hq) p).symm
  rw [e, siftedCount_eq_sum_moebius_splitCount _ hP]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [count_lift hpos (Nat.dvd_of_mem_divisors hk)]

/-- The primes excluded at level one are exactly the primes that divide 2v. -/
theorem avoid_iff {v : ℤ} {p : ℕ} (hp : p.Prime) (h : ¬((p:ℤ) ∣ 2*v)) :
    p ∈ avoids v ↔ ∀ q : ℕ, q.Prime → ¬splits v q p :=
  ⟨fun hs => hs.2.2, fun e => ⟨hp,h,e⟩⟩

private lemma prime_power_gap {a : ℤ} (ha0 : a ≠ 0)
    {w : ℤ} (hw : w ≠ 0) (hsupp : ∀ p : ℕ, p.Prime → (p:ℤ) ∣ a → (p:ℤ) ∣ w)
    {k : ℕ} (hk : 1 ≤ k)
    {x : ℕ} (hx : 2 ≤ x) :
    |psiDedekind (KummerField a k) (x : ℝ) / (kummerDeg a k : ℝ) -
      ∑ p ∈ (Finset.range x).filter (fun p => splitsInKummer a k p), Real.log (p : ℝ)| ≤
      4 * Real.sqrt (x : ℝ) * (Real.log (x : ℝ)) ^ 2 +
        Real.log (2 * (k : ℝ) * ((w.natAbs : ℝ) + 1)) := by
  classical
  let L := KummerField a k
  set n : ℝ := (kummerDeg a k : ℝ)
  have hn_pos : 0 < n := Nat.cast_pos.mpr (Module.finrank_pos (R := ℚ) (M := L))
  have hxR : (2 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
  have hlogx_pos : 0 < Real.log (x : ℝ) := Real.log_pos (by linarith)
  have hpsi_eq : psiDedekind L (x : ℝ) / n =
      ∑ m ∈ Finset.range x, dedekindVonMangoldt L m / n := by
    unfold psiDedekind
    rw [Nat.ceil_natCast, Finset.sum_div]
  have hsplit_eq : (∑ p ∈ (Finset.range x).filter (fun p => splitsInKummer a k p),
        Real.log (p : ℝ)) =
      ∑ m ∈ Finset.range x, if splitsInKummer a k m then Real.log (m : ℝ) else 0 := by
    rw [Finset.sum_filter]
  rw [hpsi_eq, hsplit_eq, ← Finset.sum_sub_distrib]
  -- Pointwise: every term in `Finset.range x` is `≥ 0` and vanishes on good primes (`p ∤ k * a`)!
  have hterm_nn : ∀ m ∈ Finset.range x,
      0 ≤ dedekindVonMangoldt L m / n - (if splitsInKummer a k m then Real.log (m : ℝ) else 0) := by
    intro m _
    split_ifs with hsp
    · have hmp : m.Prime := hsp.1
      have hma : ¬((m : ℤ) ∣ a) := hsp.2.1
      have hmk : ¬(m ∣ k) := by
        intro hd
        have h1 : m ∣ m - 1 := dvd_trans hd hsp.2.2.1
        have h2 : m ∣ 1 := (Nat.dvd_sub_iff_right hmp.pos dvd_rfl).mp h1
        exact hmp.not_dvd_one h2
      rw [dedekindVonMangoldt_kummer_prime ha0 hk hmp hmk hma]
      simp only [hsp, ↓reduceIte]
      have : n * Real.log (m : ℝ) / n = Real.log (m : ℝ) := mul_div_cancel_left₀ _ hn_pos.ne'
      linarith
    · rw [sub_zero]
      exact div_nonneg (dedekindVonMangoldt_nonneg L m) hn_pos.le
  rw [abs_of_nonneg (Finset.sum_nonneg hterm_nn)]
  -- Partition `Finset.range x` into: (good primes), (bad primes `p ∣ k * w.natAbs`), (non-primes).
  let badP : Finset ℕ := (k * w.natAbs).primeFactors
  let nonP : Finset ℕ := (Finset.range x).filter fun m =>
    ¬m.Prime ∧ dedekindVonMangoldt L m ≠ 0
  have hsub : (Finset.range x).filter (fun m =>
      dedekindVonMangoldt L m / n - (if splitsInKummer a k m then Real.log (m : ℝ) else 0) ≠ 0) ⊆
      badP ∪ nonP := by
    intro m hm
    rcases Finset.mem_filter.mp hm with ⟨hmx, hne⟩
    rw [Finset.mem_union]
    by_cases hmp : m.Prime
    · left
      have hbad : m ∣ k ∨ (m : ℤ) ∣ a := by
        by_contra hgood
        push Not at hgood
        apply hne
        rw [dedekindVonMangoldt_kummer_prime ha0 hk hmp hgood.1 hgood.2]
        split_ifs
        · rw [mul_div_cancel_left₀ _ hn_pos.ne', sub_self]
        · simp
      have ha_pos : w.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hw
      refine Nat.mem_primeFactors.mpr ⟨hmp, ?_, Nat.mul_ne_zero (by omega) ha_pos⟩
      rcases hbad with h1 | h2
      · exact dvd_mul_of_dvd_left h1 _
      · exact dvd_mul_of_dvd_right (Int.ofNat_dvd_left.mp (hsupp m hmp h2)) _
    · right
      refine Finset.mem_filter.mpr ⟨hmx, hmp, fun h0 => hne ?_⟩
      have hnot : ¬splitsInKummer a k m := fun hs => hmp hs.1
      simp [h0, hnot]
  have hsum_le : (∑ m ∈ Finset.range x,
        (dedekindVonMangoldt L m / n - (if splitsInKummer a k m then Real.log (m : ℝ) else 0))) ≤
      (∑ p ∈ badP, Real.log (p : ℝ)) + ∑ m ∈ nonP, Real.log (x : ℝ) := by
    have hfilt : (∑ m ∈ Finset.range x,
          (dedekindVonMangoldt L m / n - (if splitsInKummer a k m then Real.log (m : ℝ) else 0))) =
        ∑ m ∈ (Finset.range x).filter (fun m =>
          dedekindVonMangoldt L m / n -
            (if splitsInKummer a k m then Real.log (m : ℝ) else 0) ≠ 0),
          (dedekindVonMangoldt L m / n -
            (if splitsInKummer a k m then Real.log (m : ℝ) else 0)) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun m _ => ?_
      by_cases h : dedekindVonMangoldt L m / n -
          (if splitsInKummer a k m then Real.log (m : ℝ) else 0) = 0
      · simp [h]
      · simp [h]
    rw [hfilt]
    have h1 : (∑ m ∈ (Finset.range x).filter (fun m =>
          dedekindVonMangoldt L m / n -
            (if splitsInKummer a k m then Real.log (m : ℝ) else 0) ≠ 0),
          (dedekindVonMangoldt L m / n -
            (if splitsInKummer a k m then Real.log (m : ℝ) else 0))) ≤
        ∑ m ∈ badP ∪ nonP,
          (dedekindVonMangoldt L m / n -
            (if splitsInKummer a k m then Real.log (m : ℝ) else 0)) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun m hm _ => ?_
      split_ifs with hsp
      · have hmp : m.Prime := hsp.1
        have hma : ¬((m : ℤ) ∣ a) := hsp.2.1
        have hmk : ¬(m ∣ k) := by
          intro hd
          exact hmp.not_dvd_one ((Nat.dvd_sub_iff_right hmp.pos dvd_rfl).mp
            (dvd_trans hd hsp.2.2.1))
        rw [dedekindVonMangoldt_kummer_prime ha0 hk hmp hmk hma]
        have hdiv : (kummerDeg a k : ℝ) * Real.log (m : ℝ) / n = Real.log (m : ℝ) :=
          mul_div_cancel_left₀ _ hn_pos.ne'
        simp only [hsp, ↓reduceIte, hdiv, sub_self, le_rfl]
      · rw [sub_zero]
        exact div_nonneg (dedekindVonMangoldt_nonneg L m) hn_pos.le
    have h2 : (∑ m ∈ badP ∪ nonP,
          (dedekindVonMangoldt L m / n -
            (if splitsInKummer a k m then Real.log (m : ℝ) else 0))) ≤
        (∑ p ∈ badP, dedekindVonMangoldt L p / n) + ∑ m ∈ nonP, dedekindVonMangoldt L m / n := by
      have hunion := Finset.sum_union_inter (s₁ := badP) (s₂ := nonP)
        (f := fun m => dedekindVonMangoldt L m / n -
          (if splitsInKummer a k m then Real.log (m : ℝ) else 0))
      have hinter_nn : 0 ≤ ∑ m ∈ badP ∩ nonP,
          (dedekindVonMangoldt L m / n -
            (if splitsInKummer a k m then Real.log (m : ℝ) else 0)) := by
        refine Finset.sum_nonneg fun m hm => ?_
        have hnp : ¬m.Prime := (Finset.mem_filter.mp (Finset.mem_inter.mp hm).2).2.1
        have hnot : ¬splitsInKummer a k m := fun hs => hnp hs.1
        simp only [hnot, ↓reduceIte, sub_zero]
        exact div_nonneg (dedekindVonMangoldt_nonneg L m) hn_pos.le
      have hdrop : ∀ s : Finset ℕ, (∑ m ∈ s,
            (dedekindVonMangoldt L m / n -
              (if splitsInKummer a k m then Real.log (m : ℝ) else 0))) ≤
          ∑ m ∈ s, dedekindVonMangoldt L m / n := fun s =>
        Finset.sum_le_sum fun m _ => by
          split_ifs with hsp
          · have : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast hsp.1.one_lt.le)
            linarith
          · linarith
      linarith [hdrop badP, hdrop nonP]
    have hbad_le : (∑ p ∈ badP, dedekindVonMangoldt L p / n) ≤ ∑ p ∈ badP, Real.log (p : ℝ) := by
      refine Finset.sum_le_sum fun p hp => ?_
      have hp1 : 1 ≤ p := (Nat.prime_of_mem_primeFactors hp).pos
      rw [div_le_iff₀ hn_pos, mul_comm]
      exact dedekindVonMangoldt_le L hp1
    have hnon_le : (∑ m ∈ nonP, dedekindVonMangoldt L m / n) ≤ ∑ m ∈ nonP, Real.log (x : ℝ) := by
      refine Finset.sum_le_sum fun m hm => ?_
      rcases Finset.mem_filter.mp hm with ⟨hmx, _, hne⟩
      have hm1 : 1 ≤ m := by
        rcases Nat.eq_zero_or_pos m with rfl | hpos
        · exact absurd (dedekindVonMangoldt_zero L) hne
        · exact hpos
      have hm_le_x : (m : ℝ) ≤ (x : ℝ) := by exact_mod_cast (Finset.mem_range.mp hmx).le
      rw [div_le_iff₀ hn_pos, mul_comm]
      exact (dedekindVonMangoldt_le L hm1).trans
        (mul_le_mul_of_nonneg_left (Real.log_le_log (by exact_mod_cast hm1) hm_le_x) hn_pos.le)
    linarith
  -- Bound the bad-prime sum by `log (2 * k * (|a| + 1))`.
  have hbad_bound : (∑ p ∈ badP, Real.log (p : ℝ)) ≤
      Real.log (2 * (k : ℝ) * ((w.natAbs : ℝ) + 1)) := by
    have hka_pos : 1 ≤ k * w.natAbs := Nat.mul_pos hk (Int.natAbs_pos.mpr hw)
    refine (sum_log_primeFactors_le (k * w.natAbs) hka_pos).trans ?_
    refine Real.log_le_log (by exact_mod_cast hka_pos) ?_
    push_cast
    have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have haR : (0 : ℝ) ≤ (w.natAbs : ℝ) := Nat.cast_nonneg _
    nlinarith
  -- Bound `nonP.card ≤ 4 * √x * log x` (every `m ∈ nonP` is `p^r` with `p ≤ √x`, `2 ≤ r ≤ log₂ x`).
  have hnon_card : (nonP.card : ℝ) ≤ 4 * Real.sqrt (x : ℝ) * Real.log (x : ℝ) := by
    let P : Finset ℕ := Finset.Icc 2 (Nat.sqrt x)
    let E : Finset ℕ := Finset.Icc 2 (Nat.log 2 x)
    have hcov : nonP ⊆ (P ×ˢ E).image (fun pr => pr.1 ^ pr.2) := by
      intro m hm
      rcases Finset.mem_filter.mp hm with ⟨hmx, hnotP, hne⟩
      have hmx' : m < x := Finset.mem_range.mp hmx
      have hex : ∃ v : IsDedekindDomain.HeightOneSpectrum (𝓞 L),
          ∃ r : ℕ, 1 ≤ r ∧ (Ideal.absNorm v.asIdeal) ^ r = m := by
        by_contra hno
        apply hne
        unfold dedekindVonMangoldt
        have hzero : ∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 L),
            (if ∃ r : ℕ, 1 ≤ r ∧ (Ideal.absNorm v.asIdeal) ^ r = m then
              Real.log (Ideal.absNorm v.asIdeal) else 0) = 0 := fun v =>
          ite_eq_right fun h => absurd ⟨v, h⟩ hno
        simp_rw [hzero, tsum_zero]
      rcases hex with ⟨v, r, hr1, hr_eq⟩
      set p : Nat.Primes := primeUnder L v
      have : v.asIdeal.IsMaximal := v.isMaximal
      have : v.asIdeal.IsPrime := v.isPrime
      have : v.asIdeal.LiesOver (Ideal.span {((p : ℕ) : ℤ)}) :=
        ⟨(under_eq_span_primeUnder L v).symm⟩
      set f : ℕ := v.asIdeal.inertiaDeg ℤ
      have hf1 : 1 ≤ f := v.asIdeal.inertiaDeg_pos ℤ
      have hnorm_v : Ideal.absNorm v.asIdeal = (p : ℕ) ^ f := by
        simpa [f] using (Ideal.natAbs_pow_inertiaDeg ((p : ℕ) : ℤ) v.asIdeal).symm
      have hm_pow : (p : ℕ) ^ (f * r) = m := by rw [pow_mul, ← hnorm_v, hr_eq]
      have hfr2 : 2 ≤ f * r := by
        by_contra hlt
        have hfr1 : f * r = 1 := by nlinarith
        rw [hfr1, pow_one] at hm_pow
        exact hnotP (hm_pow ▸ p.prop)
      have hp_le : (p : ℕ) ≤ Nat.sqrt x := by
        rw [Nat.le_sqrt]
        calc (p : ℕ) * (p : ℕ) = (p : ℕ) ^ 2 := (sq _).symm
          _ ≤ (p : ℕ) ^ (f * r) := Nat.pow_le_pow_right p.prop.pos hfr2
          _ = m := hm_pow
          _ ≤ x := hmx'.le
      have hfr_le : f * r ≤ Nat.log 2 x := by
        refine Nat.le_log_of_pow_le (by norm_num) ?_
        calc 2 ^ (f * r) ≤ (p : ℕ) ^ (f * r) := Nat.pow_le_pow_left p.prop.two_le _
          _ = m := hm_pow
          _ ≤ x := hmx'.le
      rw [Finset.mem_image]
      exact ⟨((p : ℕ), f * r), Finset.mem_product.mpr
        ⟨Finset.mem_Icc.mpr ⟨p.prop.two_le, hp_le⟩, Finset.mem_Icc.mpr ⟨hfr2, hfr_le⟩⟩, hm_pow⟩
    have hcard_nat : nonP.card ≤ Nat.sqrt x * Nat.log 2 x := by
      calc nonP.card ≤ ((P ×ˢ E).image (fun pr => pr.1 ^ pr.2)).card := Finset.card_le_card hcov
        _ ≤ (P ×ˢ E).card := Finset.card_image_le
        _ = P.card * E.card := Finset.card_product P E
        _ ≤ Nat.sqrt x * Nat.log 2 x := by
            have hP : P.card ≤ Nat.sqrt x := by simp [P]
            have hE : E.card ≤ Nat.log 2 x := by simp [E]
            exact Nat.mul_le_mul hP hE
    have hsqrt_le : (Nat.sqrt x : ℝ) ≤ Real.sqrt (x : ℝ) := by
      rw [Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _), sq]
      exact_mod_cast Nat.sqrt_le x
    have hlog2_le : (Nat.log 2 x : ℝ) ≤ 4 * Real.log (x : ℝ) := by
      have hpow : (2 : ℝ) ^ (Nat.log 2 x) ≤ (x : ℝ) := by
        exact_mod_cast Nat.pow_log_le_self 2 (by omega)
      have hl := Real.log_le_log (by positivity) hpow
      rw [Real.log_pow] at hl
      have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
      nlinarith
    calc (nonP.card : ℝ) ≤ (Nat.sqrt x : ℝ) * (Nat.log 2 x : ℝ) := by exact_mod_cast hcard_nat
      _ ≤ Real.sqrt (x : ℝ) * (4 * Real.log (x : ℝ)) :=
          mul_le_mul hsqrt_le hlog2_le (Nat.cast_nonneg _) (Real.sqrt_nonneg _)
      _ = 4 * Real.sqrt (x : ℝ) * Real.log (x : ℝ) := by ring
  have hnon_sum :
      (∑ _m ∈ nonP, Real.log (x : ℝ)) ≤ 4 * Real.sqrt (x : ℝ) * (Real.log (x : ℝ)) ^ 2 := by
    rw [Finset.sum_const, nsmul_eq_mul]
    calc (nonP.card : ℝ) * Real.log (x : ℝ)
        ≤ (4 * Real.sqrt (x : ℝ) * Real.log (x : ℝ)) * Real.log (x : ℝ) :=
          mul_le_mul_of_nonneg_right hnon_card hlogx_pos.le
      _ = 4 * Real.sqrt (x : ℝ) * (Real.log (x : ℝ)) ^ 2 := by ring
  linarith

/-- Uniformity in the level comes from the height of the original fraction. -/
private theorem estimate {v : ℤ} (hv : Eligible v) {k : ℕ} (hksq : Squarefree k)
    {a : ℤ} (heq : a = liftBase v k)
    (hERH : ∀ j : ℕ, Squarefree j → ERH.ExtendedRiemannHypothesis (KummerField a j))
    (x : ℕ) (hx : 2 ≤ x) :
    |(splitCount a k x : ℝ) - (primeCountLt x : ℝ) / (kummerDeg a k : ℝ)| ≤
      10000000 * (Real.sqrt (x : ℝ) * (Real.log (x : ℝ)) ^ 3 *
        Real.log (2 * (k : ℝ) * (((2*v).natAbs : ℝ) + 1) * (x : ℝ)) +
        Real.log (2 * (k : ℝ) * (((2*v).natAbs : ℝ) + 1))) := by
  have ha0 : a ≠ 0 := heq.symm ▸ lift_ne hv.ne k
  have hw : 2*v ≠ 0 := mul_ne_zero (by decide) hv.ne
  have hsupp (p : ℕ) (hp : p.Prime) (ha : (p:ℤ) ∣ a) : (p:ℤ) ∣ 2*v :=
    (support hp k).mp (heq ▸ ha)
  have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hksq.ne_zero
  set n : ℝ := (kummerDeg a k : ℝ)
  have hn_ge1 : (1 : ℝ) ≤ n :=
    Nat.one_le_cast.mpr (Module.finrank_pos (R := ℚ) (M := KummerField a k))
  -- For `m ∈ [2, x]`, bound `|∑_{p < m, splits(a,k,p)} log p - m / n|` via `ARTIN-B4` + `B1`.
  have hmain_bound : ∀ k' : ℕ, Squarefree k' → (k' = k ∨ k' = 1) → ∀ m : ℕ, 2 ≤ m →
      |(∑ p ∈ (Finset.range m).filter (fun p => splitsInKummer a k' p), Real.log (p : ℝ)) -
        (m : ℝ) / (kummerDeg a k' : ℝ)| ≤
      1800000 * (Real.sqrt (m : ℝ) * (Real.log (m : ℝ)) ^ 3 *
          Real.log (2 * (k' : ℝ) * (((2*v).natAbs : ℝ) + 1) * (m : ℝ)) +
        Real.log (2 * (k' : ℝ) * (((2*v).natAbs : ℝ) + 1))) := by
    intro k' hk'sq hcase m hm
    have hk'1 : 1 ≤ k' := Nat.pos_of_ne_zero hk'sq.ne_zero
    obtain ⟨Z, ξ, hZξ⟩ := exists_hasCompletedDedekindZeta (KummerField a k')
    have hpsi := psiDedekind_sub_id_le_of_completed (KummerField a k') hZξ (hERH k' hk'sq)
      (by exact_mod_cast hm : (2 : ℝ) ≤ (m : ℝ))
    have hdiscr := log_discr hv hk1 hk'1 hcase
    rw [← heq] at hdiscr
    have hgap := prime_power_gap ha0 hw hsupp hk'1 hm
    set n' : ℝ := (kummerDeg a k' : ℝ)
    have hn'_pos : 0 < n' :=
      Nat.cast_pos.mpr (Module.finrank_pos (R := ℚ) (M := KummerField a k'))
    have hmR : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hlogm_pos : 0 < Real.log (m : ℝ) := Real.log_pos (by linarith)
    have hlogm_ge : (1 / 2 : ℝ) ≤ Real.log (m : ℝ) :=
      (by linarith [Real.log_two_gt_d9] : (1 / 2 : ℝ) ≤ Real.log 2).trans
        (Real.log_le_log (by norm_num) hmR)
    have hA_ge2 : (2 : ℝ) ≤ 2 * (k' : ℝ) * (((2*v).natAbs : ℝ) + 1) := by
      have : (1 : ℝ) ≤ (k' : ℝ) := by exact_mod_cast hk'1
      have : (1 : ℝ) ≤ ((2*v).natAbs : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) (2*v).natAbs]
      nlinarith
    have hlogA_nn : 0 ≤ Real.log (2 * (k' : ℝ) * (((2*v).natAbs : ℝ) + 1)) :=
      Real.log_nonneg (by linarith)
    have hlog_split : Real.log (2 * (k' : ℝ) * (((2*v).natAbs : ℝ) + 1) * (m : ℝ)) =
        Real.log (2 * (k' : ℝ) * (((2*v).natAbs : ℝ) + 1)) + Real.log (m : ℝ) :=
      Real.log_mul (by linarith) (by linarith)
    have hdiv_psi : |psiDedekind (KummerField a k') (m : ℝ) / n' - (m : ℝ) / n'| ≤
        570000 * Real.sqrt (m : ℝ) *
          ((Real.log (m : ℝ)) ^ 4 +
            2 * (Real.log (m : ℝ)) ^ 3 * Real.log (2 * (k' : ℝ) * (((2*v).natAbs : ℝ) + 1))) := by
      rw [← sub_div, abs_div, abs_of_pos hn'_pos, div_le_iff₀ hn'_pos]
      have hstep : 570000 * Real.sqrt (m : ℝ) *
            (n' * (Real.log (m : ℝ)) ^ 4 +
              (Real.log (m : ℝ)) ^ 3 * Real.log |(NumberField.discr (KummerField a k') : ℝ)|) ≤
          570000 * Real.sqrt (m : ℝ) *
            ((Real.log (m : ℝ)) ^ 4 +
              2 * (Real.log (m : ℝ)) ^ 3 *
                Real.log (2 * (k' : ℝ) * (((2*v).natAbs : ℝ) + 1))) * n' := by
        have h1 : (Real.log (m : ℝ)) ^ 3 * Real.log |(NumberField.discr (KummerField a k') : ℝ)| ≤
            (Real.log (m : ℝ)) ^ 3 * (2 * n' * Real.log (2 * (k' : ℝ) * (((2*v).natAbs : ℝ) + 1))) :=
          mul_le_mul_of_nonneg_left hdiscr (by positivity)
        have h2 : n' * (Real.log (m : ℝ)) ^ 4 +
              (Real.log (m : ℝ)) ^ 3 * Real.log |(NumberField.discr (KummerField a k') : ℝ)| ≤
            ((Real.log (m : ℝ)) ^ 4 +
              2 * (Real.log (m : ℝ)) ^ 3 *
                Real.log (2 * (k' : ℝ) * (((2*v).natAbs : ℝ) + 1))) * n' := by
          linarith
        have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 570000 * Real.sqrt (m : ℝ) by positivity)
        linarith
      exact hpsi.trans hstep
    have htri :
        |(∑ p ∈ (Finset.range m).filter (fun p => splitsInKummer a k' p), Real.log (p : ℝ)) -
          (m : ℝ) / n'| ≤
        |psiDedekind (KummerField a k') (m : ℝ) / n' -
          ∑ p ∈ (Finset.range m).filter (fun p => splitsInKummer a k' p), Real.log (p : ℝ)| +
        |psiDedekind (KummerField a k') (m : ℝ) / n' - (m : ℝ) / n'| := by
      have heq :
          (∑ p ∈ (Finset.range m).filter (fun p => splitsInKummer a k' p), Real.log (p : ℝ)) -
            (m : ℝ) / n' =
          -(psiDedekind (KummerField a k') (m : ℝ) / n' -
            ∑ p ∈ (Finset.range m).filter (fun p => splitsInKummer a k' p), Real.log (p : ℝ)) +
          (psiDedekind (KummerField a k') (m : ℝ) / n' - (m : ℝ) / n') := by ring
      rw [heq]
      exact (abs_add_le _ _).trans (by rw [abs_neg])
    have hpow24 : (Real.log (m : ℝ)) ^ 2 ≤ 4 * (Real.log (m : ℝ)) ^ 4 := by
      have hsq : (1 / 4 : ℝ) ≤ (Real.log (m : ℝ)) ^ 2 := by nlinarith only [hlogm_ge]
      nlinarith only [hsq, sq_nonneg (Real.log (m : ℝ))]
    have hsq_term : 4 * Real.sqrt (m : ℝ) * (Real.log (m : ℝ)) ^ 2 ≤
        16 * Real.sqrt (m : ℝ) * (Real.log (m : ℝ)) ^ 4 := by
      nlinarith only [hpow24, Real.sqrt_nonneg (m : ℝ)]
    have hlog4_le : Real.sqrt (m : ℝ) * (Real.log (m : ℝ)) ^ 4 ≤
        Real.sqrt (m : ℝ) * (Real.log (m : ℝ)) ^ 3 *
          Real.log (2 * (k' : ℝ) * (((2*v).natAbs : ℝ) + 1) * (m : ℝ)) := by
      rw [hlog_split]
      have : 0 ≤ Real.sqrt (m : ℝ) * (Real.log (m : ℝ)) ^ 3 *
          Real.log (2 * (k' : ℝ) * (((2*v).natAbs : ℝ) + 1)) := by positivity
      linarith [show Real.sqrt (m : ℝ) * (Real.log (m : ℝ)) ^ 3 *
        (Real.log (2 * (k' : ℝ) * (((2*v).natAbs : ℝ) + 1)) + Real.log (m : ℝ)) =
        Real.sqrt (m : ℝ) * (Real.log (m : ℝ)) ^ 3 *
          Real.log (2 * (k' : ℝ) * (((2*v).natAbs : ℝ) + 1)) +
        Real.sqrt (m : ℝ) * (Real.log (m : ℝ)) ^ 4 by ring]
    have hlog3A_le : Real.sqrt (m : ℝ) * (Real.log (m : ℝ)) ^ 3 *
          Real.log (2 * (k' : ℝ) * (((2*v).natAbs : ℝ) + 1)) ≤
        Real.sqrt (m : ℝ) * (Real.log (m : ℝ)) ^ 3 *
          Real.log (2 * (k' : ℝ) * (((2*v).natAbs : ℝ) + 1) * (m : ℝ)) := by
      rw [hlog_split]
      have : 0 ≤ Real.sqrt (m : ℝ) * (Real.log (m : ℝ)) ^ 4 := by positivity
      linarith [show Real.sqrt (m : ℝ) * (Real.log (m : ℝ)) ^ 3 *
        (Real.log (2 * (k' : ℝ) * (((2*v).natAbs : ℝ) + 1)) + Real.log (m : ℝ)) =
        Real.sqrt (m : ℝ) * (Real.log (m : ℝ)) ^ 3 *
          Real.log (2 * (k' : ℝ) * (((2*v).natAbs : ℝ) + 1)) +
        Real.sqrt (m : ℝ) * (Real.log (m : ℝ)) ^ 4 by ring]
    have hbig : 570000 * Real.sqrt (m : ℝ) *
          ((Real.log (m : ℝ)) ^ 4 +
            2 * (Real.log (m : ℝ)) ^ 3 * Real.log (2 * (k' : ℝ) * (((2*v).natAbs : ℝ) + 1))) ≤
        1710000 * (Real.sqrt (m : ℝ) * (Real.log (m : ℝ)) ^ 3 *
          Real.log (2 * (k' : ℝ) * (((2*v).natAbs : ℝ) + 1) * (m : ℝ))) := by
      linarith only [hlog4_le, hlog3A_le]
    have hnn_big : 0 ≤ Real.sqrt (m : ℝ) * (Real.log (m : ℝ)) ^ 3 *
        Real.log (2 * (k' : ℝ) * (((2*v).natAbs : ℝ) + 1) * (m : ℝ)) := by
      rw [hlog_split]; positivity
    linarith only [htri, hgap, hdiv_psi, hsq_term, hlog4_le, hbig, hlogA_nn, hnn_big]
  -- Now apply `abel_sum_div_log_le` to `f(p) = 1_{splits(a,k,p)} - (1/n) * 1_{p.Prime}`!
  let f : ℕ → ℝ := fun p =>
    (if splitsInKummer a k p then (1 : ℝ) else 0) - (if p.Prime then (1 : ℝ) / n else 0)
  have hf0 : f 0 = 0 := by
    have h1 : ¬splitsInKummer a k 0 := fun h => Nat.not_prime_zero h.1
    simp [f, h1, Nat.not_prime_zero]
  have hf1 : f 1 = 0 := by
    have h1 : ¬splitsInKummer a k 1 := fun h => Nat.not_prime_one h.1
    simp [f, h1, Nat.not_prime_one]
  set B : ℝ := 4000000 * (Real.sqrt (x : ℝ) * (Real.log (x : ℝ)) ^ 3 *
        Real.log (2 * (k : ℝ) * (((2*v).natAbs : ℝ) + 1) * (x : ℝ)) +
      Real.log (2 * (k : ℝ) * (((2*v).natAbs : ℝ) + 1)))
  have hB_nn : 0 ≤ B := by
    have hxR : (2 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
    have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
    have hlogx : 0 ≤ Real.log (x : ℝ) := Real.log_nonneg (by linarith)
    have hA2 : (2 : ℝ) ≤ 2 * (k : ℝ) * (((2*v).natAbs : ℝ) + 1) :=
      by nlinarith [Nat.cast_nonneg (α := ℝ) (2*v).natAbs]
    have hlogA : 0 ≤ Real.log (2 * (k : ℝ) * (((2*v).natAbs : ℝ) + 1)) :=
      Real.log_nonneg (by linarith)
    have hlogAx : 0 ≤ Real.log (2 * (k : ℝ) * (((2*v).natAbs : ℝ) + 1) * (x : ℝ)) :=
      Real.log_nonneg (by nlinarith)
    positivity
  have hS_bound : ∀ m : ℕ, 2 ≤ m → m ≤ x → |∑ p ∈ Finset.range m, f p * Real.log (p : ℝ)| ≤ B := by
    intro m hm hmx
    have hsum_eq : (∑ p ∈ Finset.range m, f p * Real.log (p : ℝ)) =
        (∑ p ∈ (Finset.range m).filter (fun p => splitsInKummer a k p), Real.log (p : ℝ)) -
        (1 / n) * (∑ p ∈ (Finset.range m).filter Nat.Prime, Real.log (p : ℝ)) := by
      simp only [f, sub_mul, Finset.sum_sub_distrib, Finset.sum_filter]
      congr 1
      · refine Finset.sum_congr rfl fun p _ => by split_ifs <;> ring
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => by split_ifs <;> ring
    rw [hsum_eq]
    -- Compare `∑_{p < m, p.Prime} log p` to `∑_{p < m, splits(a, 1, p)} log p` (diff: `p ∣ a`).
    have h1_diff : |(∑ p ∈ (Finset.range m).filter Nat.Prime, Real.log (p : ℝ)) -
          (∑ p ∈ (Finset.range m).filter (fun p => splitsInKummer a 1 p), Real.log (p : ℝ))| ≤
        Real.log (2 * (k : ℝ) * (((2*v).natAbs : ℝ) + 1)) := by
      have hsub1 : (Finset.range m).filter (fun p => splitsInKummer a 1 p) ⊆
          (Finset.range m).filter Nat.Prime := fun p hp => by
        rcases Finset.mem_filter.mp hp with ⟨h1, h2⟩
        exact Finset.mem_filter.mpr ⟨h1, h2.1⟩
      rw [← Finset.sum_sdiff hsub1, add_sub_cancel_right]
      have hsdiff_sub : ((Finset.range m).filter Nat.Prime \
            (Finset.range m).filter (fun p => splitsInKummer a 1 p)) ⊆ (2*v).natAbs.primeFactors := by
        intro p hp
        rcases Finset.mem_sdiff.mp hp with ⟨hp1, hp2⟩
        rcases Finset.mem_filter.mp hp1 with ⟨hpm, hpp⟩
        have hnot : ¬splitsInKummer a 1 p := fun h => hp2 (Finset.mem_filter.mpr ⟨hpm, h⟩)
        have hpa : (p : ℤ) ∣ a := by
          by_contra hnd
          apply hnot
          have : Fact p.Prime := ⟨hpp⟩
          have ha_ne : (a : ZMod p) ≠ 0 := by rwa [ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd]
          refine ⟨hpp, hnd, one_dvd _, ?_⟩
          rw [Nat.div_one]
          exact ZMod.pow_card_sub_one_eq_one ha_ne
        exact Nat.mem_primeFactors.mpr ⟨hpp, Int.ofNat_dvd_left.mp (hsupp p hpp hpa), Int.natAbs_ne_zero.mpr hw⟩
      rw [abs_of_nonneg (Finset.sum_nonneg fun p hp =>
        Real.log_nonneg
          (Nat.one_le_cast.mpr (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).2.one_lt.le))]
      have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsdiff_sub fun p hp _ =>
        Real.log_nonneg (Nat.one_le_cast.mpr (Nat.prime_of_mem_primeFactors hp).one_lt.le)
      have h2 := sum_log_primeFactors_le (2*v).natAbs (Int.natAbs_pos.mpr hw)
      have h3 : Real.log ((2*v).natAbs : ℝ) ≤ Real.log (2 * (k : ℝ) * (((2*v).natAbs : ℝ) + 1)) := by
        refine Real.log_le_log (by exact_mod_cast Int.natAbs_pos.mpr hw) ?_
        have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
        have haR : (0 : ℝ) ≤ ((2*v).natAbs : ℝ) := Nat.cast_nonneg _
        nlinarith
      linarith
    have hb_k := hmain_bound k hksq (.inl rfl) m hm
    have hb_1 := hmain_bound 1 squarefree_one (.inr rfl) m hm
    rw [kummerDeg_one, Nat.cast_one, div_one] at hb_1
    have hmono : Real.sqrt (m : ℝ) * (Real.log (m : ℝ)) ^ 3 *
          Real.log (2 * (k : ℝ) * (((2*v).natAbs : ℝ) + 1) * (m : ℝ)) ≤
        Real.sqrt (x : ℝ) * (Real.log (x : ℝ)) ^ 3 *
          Real.log (2 * (k : ℝ) * (((2*v).natAbs : ℝ) + 1) * (x : ℝ)) := by
      have hmxR : (m : ℝ) ≤ (x : ℝ) := by exact_mod_cast hmx
      have hmR : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
      have hA_pos : (0 : ℝ) < 2 * (k : ℝ) * (((2*v).natAbs : ℝ) + 1) := by positivity
      have h1 : Real.sqrt (m : ℝ) ≤ Real.sqrt (x : ℝ) := Real.sqrt_le_sqrt hmxR
      have h2 : (Real.log (m : ℝ)) ^ 3 ≤ (Real.log (x : ℝ)) ^ 3 :=
        pow_le_pow_left₀ (Real.log_nonneg (by linarith)) (Real.log_le_log (by linarith) hmxR) 3
      have h3 : Real.log (2 * (k : ℝ) * (((2*v).natAbs : ℝ) + 1) * (m : ℝ)) ≤
          Real.log (2 * (k : ℝ) * (((2*v).natAbs : ℝ) + 1) * (x : ℝ)) :=
        Real.log_le_log (by positivity) (by nlinarith)
      have hA2 : (2 : ℝ) ≤ 2 * (k : ℝ) * (((2*v).natAbs : ℝ) + 1) :=
        by nlinarith [Nat.cast_nonneg (α := ℝ) (2*v).natAbs]
      have h3nn : 0 ≤ Real.log (2 * (k : ℝ) * (((2*v).natAbs : ℝ) + 1) * (m : ℝ)) :=
        Real.log_nonneg (by nlinarith)
      gcongr
    have h1_le_k : Real.sqrt (m : ℝ) * (Real.log (m : ℝ)) ^ 3 *
          Real.log (2 * (1 : ℕ) * (((2*v).natAbs : ℝ) + 1) * (m : ℝ)) +
          Real.log (2 * (1 : ℕ) * (((2*v).natAbs : ℝ) + 1)) ≤
        Real.sqrt (x : ℝ) * (Real.log (x : ℝ)) ^ 3 *
          Real.log (2 * (k : ℝ) * (((2*v).natAbs : ℝ) + 1) * (x : ℝ)) +
          Real.log (2 * (k : ℝ) * (((2*v).natAbs : ℝ) + 1)) := by
      have hmR : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
      have ha_nn : (0 : ℝ) ≤ ((2*v).natAbs : ℝ) := Nat.cast_nonneg _
      have hA_le : 2 * ((1 : ℕ) : ℝ) * (((2*v).natAbs : ℝ) + 1) ≤
          2 * (k : ℝ) * (((2*v).natAbs : ℝ) + 1) := by
        rw [Nat.cast_one]; nlinarith only [hkR, ha_nn]
      have hA1_pos : (0 : ℝ) < 2 * ((1 : ℕ) : ℝ) * (((2*v).natAbs : ℝ) + 1) := by positivity
      have hlogA_le : Real.log (2 * ((1 : ℕ) : ℝ) * (((2*v).natAbs : ℝ) + 1)) ≤
          Real.log (2 * (k : ℝ) * (((2*v).natAbs : ℝ) + 1)) :=
        Real.log_le_log hA1_pos hA_le
      have hlogAm_le : Real.log (2 * ((1 : ℕ) : ℝ) * (((2*v).natAbs : ℝ) + 1) * (m : ℝ)) ≤
          Real.log (2 * (k : ℝ) * (((2*v).natAbs : ℝ) + 1) * (m : ℝ)) :=
        Real.log_le_log (by positivity) (by nlinarith only [hA_le, hmR])
      have hpart1 : Real.sqrt (m : ℝ) * (Real.log (m : ℝ)) ^ 3 *
            Real.log (2 * ((1 : ℕ) : ℝ) * (((2*v).natAbs : ℝ) + 1) * (m : ℝ)) ≤
          Real.sqrt (m : ℝ) * (Real.log (m : ℝ)) ^ 3 *
            Real.log (2 * (k : ℝ) * (((2*v).natAbs : ℝ) + 1) * (m : ℝ)) :=
        mul_le_mul_of_nonneg_left hlogAm_le (by
          have : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by linarith only [hmR])
          positivity)
      linarith only [hpart1, hmono, hlogA_le]
    have hrew : (∑ p ∈ (Finset.range m).filter (fun p => splitsInKummer a k p), Real.log (p : ℝ)) -
          (1 / n) * (∑ p ∈ (Finset.range m).filter Nat.Prime, Real.log (p : ℝ)) =
        ((∑ p ∈ (Finset.range m).filter (fun p => splitsInKummer a k p), Real.log (p : ℝ)) -
          (m : ℝ) / n) -
        (1 / n) * ((∑ p ∈ (Finset.range m).filter Nat.Prime, Real.log (p : ℝ)) -
          (∑ p ∈ (Finset.range m).filter (fun p => splitsInKummer a 1 p), Real.log (p : ℝ))) -
        (1 / n) *
          ((∑ p ∈ (Finset.range m).filter (fun p => splitsInKummer a 1 p), Real.log (p : ℝ)) -
          (m : ℝ)) := by ring
    rw [hrew]
    have hinv_n : |(1 / n : ℝ)| ≤ 1 := by
      rw [abs_of_pos (by positivity), one_div]
      exact inv_le_one_of_one_le₀ hn_ge1
    have ht1 := abs_sub ((∑ p ∈ (Finset.range m).filter (fun p => splitsInKummer a k p),
        Real.log (p : ℝ)) - (m : ℝ) / n -
      (1 / n) * ((∑ p ∈ (Finset.range m).filter Nat.Prime, Real.log (p : ℝ)) -
        (∑ p ∈ (Finset.range m).filter (fun p => splitsInKummer a 1 p), Real.log (p : ℝ))))
      ((1 / n) * ((∑ p ∈ (Finset.range m).filter (fun p => splitsInKummer a 1 p),
        Real.log (p : ℝ)) - (m : ℝ)))
    have ht2 := abs_sub ((∑ p ∈ (Finset.range m).filter (fun p => splitsInKummer a k p),
        Real.log (p : ℝ)) - (m : ℝ) / n)
      ((1 / n) * ((∑ p ∈ (Finset.range m).filter Nat.Prime, Real.log (p : ℝ)) -
        (∑ p ∈ (Finset.range m).filter (fun p => splitsInKummer a 1 p), Real.log (p : ℝ))))
    have hterm2 : |(1 / n) * ((∑ p ∈ (Finset.range m).filter Nat.Prime, Real.log (p : ℝ)) -
          (∑ p ∈ (Finset.range m).filter (fun p => splitsInKummer a 1 p), Real.log (p : ℝ)))| ≤
        Real.log (2 * (k : ℝ) * (((2*v).natAbs : ℝ) + 1)) := by
      rw [abs_mul]
      exact (mul_le_mul hinv_n h1_diff (abs_nonneg _) zero_le_one).trans (by rw [one_mul])
    have hterm3 : |(1 / n) * ((∑ p ∈ (Finset.range m).filter (fun p => splitsInKummer a 1 p),
          Real.log (p : ℝ)) - (m : ℝ))| ≤
        1800000 * (Real.sqrt (x : ℝ) * (Real.log (x : ℝ)) ^ 3 *
            Real.log (2 * (k : ℝ) * (((2*v).natAbs : ℝ) + 1) * (x : ℝ)) +
          Real.log (2 * (k : ℝ) * (((2*v).natAbs : ℝ) + 1))) := by
      rw [abs_mul]
      have hb_1' : |(∑ p ∈ (Finset.range m).filter (fun p => splitsInKummer a 1 p),
            Real.log (p : ℝ)) - (m : ℝ)| ≤
          1800000 * (Real.sqrt (x : ℝ) * (Real.log (x : ℝ)) ^ 3 *
              Real.log (2 * (k : ℝ) * (((2*v).natAbs : ℝ) + 1) * (x : ℝ)) +
            Real.log (2 * (k : ℝ) * (((2*v).natAbs : ℝ) + 1))) := by
        have h1' : Real.sqrt (m : ℝ) * (Real.log (m : ℝ)) ^ 3 *
              Real.log (2 * (1 : ℝ) * (((2*v).natAbs : ℝ) + 1) * (m : ℝ)) +
              Real.log (2 * (1 : ℝ) * (((2*v).natAbs : ℝ) + 1)) ≤
            Real.sqrt (x : ℝ) * (Real.log (x : ℝ)) ^ 3 *
              Real.log (2 * (k : ℝ) * (((2*v).natAbs : ℝ) + 1) * (x : ℝ)) +
              Real.log (2 * (k : ℝ) * (((2*v).natAbs : ℝ) + 1)) := by
          simpa using h1_le_k
        linarith only [hb_1, h1']
      exact (mul_le_mul hinv_n hb_1' (abs_nonneg _) zero_le_one).trans (by rw [one_mul])
    have hlogA_nn : 0 ≤ Real.log (2 * (k : ℝ) * (((2*v).natAbs : ℝ) + 1)) :=
      Real.log_nonneg (by
        have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
        nlinarith [Nat.cast_nonneg (α := ℝ) (2*v).natAbs])
    have hterm1 :
        |(∑ p ∈ (Finset.range m).filter (fun p => splitsInKummer a k p), Real.log (p : ℝ)) -
          (m : ℝ) / n| ≤
        1800000 * (Real.sqrt (x : ℝ) * (Real.log (x : ℝ)) ^ 3 *
            Real.log (2 * (k : ℝ) * (((2*v).natAbs : ℝ) + 1) * (x : ℝ)) +
          Real.log (2 * (k : ℝ) * (((2*v).natAbs : ℝ) + 1))) := by
      linarith only [hb_k, hmono]
    have hlogAx_nn : 0 ≤ Real.sqrt (x : ℝ) * (Real.log (x : ℝ)) ^ 3 *
        Real.log (2 * (k : ℝ) * (((2*v).natAbs : ℝ) + 1) * (x : ℝ)) := by
      have hxR : (2 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
      have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
      have ha_nn : (0 : ℝ) ≤ ((2*v).natAbs : ℝ) := Nat.cast_nonneg _
      have : 0 ≤ Real.log (x : ℝ) := Real.log_nonneg (by linarith only [hxR])
      have hA2 : (2 : ℝ) ≤ 2 * (k : ℝ) * (((2*v).natAbs : ℝ) + 1) :=
        by nlinarith only [hkR, ha_nn]
      have : 0 ≤ Real.log (2 * (k : ℝ) * (((2*v).natAbs : ℝ) + 1) * (x : ℝ)) :=
        Real.log_nonneg (by nlinarith only [hA2, hxR])
      positivity
    dsimp only [B]
    linarith only [ht1, ht2, hterm1, hterm2, hterm3, hlogA_nn, hlogAx_nn]
  have habel := abel_sum_div_log_le f hf0 hf1 hx hB_nn hS_bound
  have hf_sum : (∑ p ∈ Finset.range x, f p) =
      (splitCount a k x : ℝ) - (primeCountLt x : ℝ) / n := by
    simp only [f, Finset.sum_sub_distrib, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
      mul_one, splitCount, primeCountLt]
    ring
  rw [hf_sum] at habel
  have hB2 : 2 * B ≤ 10000000 * (Real.sqrt (x : ℝ) * (Real.log (x : ℝ)) ^ 3 *
        Real.log (2 * (k : ℝ) * (((2*v).natAbs : ℝ) + 1) * (x : ℝ)) +
      Real.log (2 * (k : ℝ) * (((2*v).natAbs : ℝ) + 1))) := by
    dsimp only [B]
    have hxR : (2 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
    have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
    have ha_nn : (0 : ℝ) ≤ ((2*v).natAbs : ℝ) := Nat.cast_nonneg _
    have hA2 : (2 : ℝ) ≤ 2 * (k : ℝ) * (((2*v).natAbs : ℝ) + 1) := by nlinarith only [hkR, ha_nn]
    have h1 : 0 ≤ Real.sqrt (x : ℝ) * (Real.log (x : ℝ)) ^ 3 *
        Real.log (2 * (k : ℝ) * (((2*v).natAbs : ℝ) + 1) * (x : ℝ)) := by
      have : 0 ≤ Real.log (x : ℝ) := Real.log_nonneg (by linarith only [hxR])
      have : 0 ≤ Real.log (2 * (k : ℝ) * (((2*v).natAbs : ℝ) + 1) * (x : ℝ)) :=
        Real.log_nonneg (by nlinarith only [hA2, hxR])
      positivity
    have h2 : 0 ≤ Real.log (2 * (k : ℝ) * (((2*v).natAbs : ℝ) + 1)) :=
      Real.log_nonneg (by linarith only [hA2])
    linarith only [h1, h2]
  exact habel.trans hB2

def UniformBound (a : ℤ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, Squarefree k → ∀ x : ℕ, 2 ≤ x →
    |(splitPrimes a k x : ℝ) - (primeCountLt x : ℝ) / (kummerDeg 2 k : ℝ)| ≤
      C * (Real.sqrt (x : ℝ) * (Real.log (x : ℝ)) ^ 3 *
        Real.log (2 * (k : ℝ) * (((2*a).natAbs : ℝ) + 1) * (x : ℝ)) +
        Real.log (2 * (k : ℝ) * (((2*a).natAbs : ℝ) + 1)))

theorem uniform {v : ℤ} (hv : Eligible v)
    (erh : ∀ a : ℤ, ∀ j : ℕ, Squarefree j → ERH.ExtendedRiemannHypothesis (KummerField a j)) :
    UniformBound v := by
  refine ⟨10000000, by norm_num, fun k hk x hx => ?_⟩
  have t := estimate hv hk rfl (erh _) x hx
  rw [count_lift (Nat.pos_of_ne_zero hk.ne_zero) (dvd_refl _), degree_eq hv hk] at t
  exact t

#print axioms uniform

end
end NumberTheory.PrimitiveRoots.Radicals
