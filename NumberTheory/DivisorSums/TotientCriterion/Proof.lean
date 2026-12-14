import Main
import Mathlib
import Mathlib.Tactic
import Robin1984.Equivalence.RobinLemmaTwo
import Robin1984.Finite.FiniteLogCertificate
import Robin1984.NicolasLandau.NicolasFunction
import Robin1984.NicolasLandau.ZeroConstantBound

/-! # A primorial bound for Euler’s totient

Left to Solve: https://lefttosolve.com/p/mo-311650
See README.md for the precise scope of this formal result. -/

-- SPDX-License-Identifier: Apache-2.0
-- Copyright 2026 Guillaume Baud and the Left to Solve contributors.
-- Adapted from https://github.com/lefttosolve2/open-math-agents/tree/25819cc3c45f622f677773c564da0d9889a7be3a
-- Statement by @LordMike. Arithmetic comparison and reduction adapted from
-- proofs/mo-311650.R1.H2.lean and reductions/mo-311650.R1.lean.
-- Local changes: separate the target, omit the conjecture, name the arithmetic
-- theorem and prove the quantitative estimate on primorials.
-- The RH theorem is from Alpöge and Claude's readable edition.
-- The weighted integral estimates are from Robin1984 by @kimihiro64,
-- ported to Lean 4.35 by Sky (@ChironTheCentaur).

namespace OMA.S_mo_311650

/-- `s n`: the least `k` with `n ≤ N_k`, where `N_k` is the product of the first `k` primes. -/
noncomputable def s (n : ℕ) : ℕ := sInf {k | n ≤ ∏ i ∈ Finset.range k, Nat.nth Nat.Prime i}

end OMA.S_mo_311650

namespace OMA.R_mo_311650_R1
open Finset OMA.S_mo_311650

/-- Nicolas's quantitative margin on primorials and the converse of his
primorial criterion. The forward estimate below uses an even-prime-power
lower bound and a finite integer certificate. -/
def H1 : Prop :=
  let P := fun k : ℕ => ∏ i ∈ range k,Nat.nth Nat.Prime i
  let M := fun n : ℕ => Real.exp Real.eulerMascheroniConstant * Real.log (Real.log n)
  (RiemannHypothesis → ∀ k : ℕ, 2 ≤ k →
    ((P k).totient : ℝ) / P k * (1+1/(Nat.nth Nat.Prime (k-1):ℝ)) * M (P k) < 1) ∧
  ((∀ k : ℕ, 2 ≤ k → ((P k).totient : ℝ) / P k * M (P k) < 1) → RiemannHypothesis)

/-- Arithmetic comparison for the distinct prime divisors of an arbitrary
integer with those of the first primorial at least as large. -/
def H2 : Prop := ∀ n : ℕ, 2 < n →
  let k := s n
  let P := ∏ i ∈ range k, Nat.nth Nat.Prime i
  (n.totient : ℝ) / n ≤ (2:ℝ)^((k:ℤ)-n.primeFactors.card) *
    ((P.totient:ℝ)/P*(1+1/(Nat.nth Nat.Prime (k-1):ℝ)))

theorem main : H1 → H2 → (RiemannHypothesis ↔ ∀ n : ℕ, 2 < n →
    (Nat.totient n : ℝ) < n * (2 : ℝ) ^ ((s n : ℤ) - n.primeFactors.card) /
      (Real.exp Real.eulerMascheroniConstant * Real.log (Real.log n))) := by
  classical
  let P (k : ℕ) := ∏ i ∈ range k, Nat.nth Nat.Prime i
  let M (n : ℕ) := Real.exp Real.eulerMascheroniConstant * Real.log (Real.log n)
  have pr (i : ℕ) := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i
  have inc := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have pos (k : ℕ) : 0 < P k := prod_pos (fun i _ => (pr i).pos)
  have mono : StrictMono P := strictMono_nat_of_lt_succ fun k => by
    change P k < ∏ i ∈ range (k+1), Nat.nth Nat.Prime i
    rw [prod_range_succ]
    exact lt_mul_of_one_lt_right (pos k) (pr k).one_lt
  have covers (n : ℕ) : n ≤ P (s n) :=
    Nat.sInf_mem (s := {k | n ≤ P k}) ⟨n,mono.le_apply⟩
  have index (k : ℕ) : s (P k)=k := le_antisymm
    (Nat.sInf_le (s:={j | P k≤P j}) (show P k ≤ P k from le_rfl)) (mono.le_iff_le.mp (covers (P k)))
  have card (k : ℕ) : (P k).primeFactors.card=k := by
    let T := (range k).image (Nat.nth Nat.Prime)
    have pf : ∀ p∈T,p.Prime := by
      intro p hp; obtain ⟨i,_,rfl⟩ := mem_image.mp hp; exact pr i
    have eq : ∏ p∈T,p=P k := prod_image (fun _ _ _ _ h => inc.injective h)
    rw [←eq,Nat.primeFactors_prod pf,card_image_of_injective _ inc.injective,card_range]
  have one : P 1 = 2 := by simp [P,Nat.nth_prime_zero_eq_two]
  have large (k : ℕ) (hk : 2≤k) : 2<P k := one ▸ mono (show 1<k by omega)
  have mpos (n : ℕ) (hn : 2<n) : 0<M n := by
    apply mul_pos (Real.exp_pos _) (Real.log_pos _)
    apply (Real.lt_log_iff_exp_lt (by positivity : (0:ℝ)<n)).mpr
    exact Real.exp_one_lt_three.trans_le (by exact_mod_cast (show 3≤n by omega))
  intro h1 h2
  constructor
  · intro rh n hn
    let k := s n
    have k2 : 2≤k := by
      by_contra! small
      have upper := (covers n).trans (mono.monotone (show s n≤1 by omega))
      omega
    let f := ((P k).totient:ℝ)/P k*(1+1/(Nat.nth Nat.Prime (k-1):ℝ))
    let w := (2:ℝ)^((k:ℤ)-n.primeFactors.card)
    have rel : (n.totient:ℝ)/n≤w*f := h2 n hn
    have margin : f*M (P k)<1 := h1.1 rh k k2
    have non : 0≤f := by dsimp [f]; positivity
    have wp : 0<w := by dsimp [w]; positivity
    have mm : M n≤M (P k) := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      exact Real.log_le_log (Real.log_pos (by exact_mod_cast (show 1<n by omega)))
        (Real.log_le_log (by positivity) (by exact_mod_cast covers n))
    have hh : (n.totient:ℝ)/n*M n < w := calc
      _ ≤ (w*f)*M n := mul_le_mul_of_nonneg_right rel (mpos n hn).le
      _ ≤ (w*f)*M (P k) := mul_le_mul_of_nonneg_left mm (mul_nonneg wp.le non)
      _ < w := by simpa [mul_assoc] using mul_lt_mul_of_pos_left margin wp
    apply (lt_div_iff₀ (mpos n hn)).mpr
    have tmp := (div_lt_iff₀ (by positivity : (0:ℝ)<n)).mp
      (show (n.totient:ℝ)*M n/n<w by simpa only [div_mul_eq_mul_div] using hh)
    simpa [w,k,mul_comm] using tmp
  · intro all
    apply h1.2
    intro k hk
    have enough := large k hk
    have h := all (P k) enough
    rw [index,card,sub_self,zpow_zero,mul_one] at h
    have hm := (lt_div_iff₀ (mpos (P k) enough)).mp h
    rw [div_mul_eq_mul_div]
    exact (div_lt_one (by exact_mod_cast pos k : (0:ℝ)<P k)).mpr hm

end OMA.R_mo_311650_R1

namespace PrimorialBound
open Finset Real

noncomputable def weight (x : ℝ) := 2 * (1 - x⁻¹)
noncomputable def curve (x : ℝ) := log (exp x - 1) - x + log 2

theorem curve_log {x : ℝ} (hx : 1 < x) : curve (log x) = log (weight x) := by
  have hp : 0 < x := by linarith
  have h : weight x = (x-1)/x * 2 := by unfold weight; field_simp
  rw [h, log_mul (by positivity) (by norm_num), log_div (by linarith) hp.ne', curve, exp_log hp]

theorem weight_pos {x : ℝ} (hx : 1 < x) : 0 < weight x := by
  unfold weight
  have := (inv_lt_one₀ (by linarith : 0 < x)).2 hx
  linarith

theorem weight_mono {x y : ℝ} (hx : 0 < x) (h : x ≤ y) : weight x ≤ weight y := by
  unfold weight
  linarith [inv_anti₀ hx h]

theorem curve_concave : ConcaveOn ℝ (Set.Ioi 0) curve := by
  have hd (x : ℝ) (hx : 0 < x) : HasDerivAt curve (1 / (exp x - 1)) x := by
    have he : 1 < exp x := one_lt_exp_iff.mpr hx
    convert (((Real.hasDerivAt_exp x).sub_const 1).log (by linarith)).sub (hasDerivAt_id x)
      |>.add_const (log 2) using 1
    all_goals try rfl
    all_goals change 1/(exp x-1) = exp x/(exp x-1) - 1
    all_goals field_simp [show exp x - 1 ≠ 0 by linarith]
    all_goals ring
  apply AntitoneOn.concaveOn_of_deriv (convex_Ioi 0)
  · exact fun x hx => (hd x hx).continuousAt.continuousWithinAt
  · exact fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt
  · intro x hx y hy hxy
    have hx' : 0 < x := interior_subset hx
    have hy' : 0 < y := interior_subset hy
    rw [(hd x hx').deriv, (hd y hy').deriv]
    exact one_div_le_one_div_of_le (sub_pos.mpr (one_lt_exp_iff.mpr hx')) (by gcongr)

-- Interpolate a lower affine bound, or extrapolate an upper affine bound.
theorem chord {a x b t c : ℝ} (ha : 0 < a) (hax : a ≤ x) (hxb : x ≤ b)
    (h₁ : t*a+c ≤ curve a) (h₂ : t*b+c ≤ curve b) : t*x+c ≤ curve x := by
  rcases hax.eq_or_lt with rfl | hax
  · exact h₁
  rcases hxb.eq_or_lt with rfl | hxb
  · exact h₂
  have h := curve_concave.slope_anti_adjacent (show a ∈ Set.Ioi 0 from ha)
    (show b ∈ Set.Ioi 0 by exact ha.trans (hax.trans hxb)) hax hxb
  rw [div_le_div_iff₀ (sub_pos.mpr hxb) (sub_pos.mpr hax)] at h
  by_contra! hbad
  nlinarith only [h, mul_nonneg (sub_nonneg.mpr h₁) (sub_pos.mpr hxb).le,
    mul_nonneg (sub_nonneg.mpr h₂) (sub_pos.mpr hax).le,
    mul_pos (sub_pos.mpr hbad) (sub_pos.mpr (hax.trans hxb))]

theorem extrapolate {a b x t c : ℝ} (ha : 0 < a) (hab : a < b) (hbx : b ≤ x)
    (h₁ : t*a+c ≤ curve a) (h₂ : curve b ≤ t*b+c) : curve x ≤ t*x+c := by
  rcases hbx.eq_or_lt with rfl | hbx
  · exact h₂
  have h := curve_concave.slope_anti_adjacent (show a ∈ Set.Ioi 0 from ha)
    (show x ∈ Set.Ioi 0 from ha.trans (hab.trans hbx)) hab hbx
  rw [div_le_div_iff₀ (sub_pos.mpr hbx) (sub_pos.mpr hab)] at h
  by_contra! hbad
  nlinarith only [h, mul_nonneg (sub_nonneg.mpr h₁) (sub_pos.mpr hbx).le,
    mul_nonneg (sub_nonneg.mpr h₂) (sub_pos.mpr (hab.trans hbx)).le,
    mul_pos (sub_pos.mpr hbad) (sub_pos.mpr hab)]

-- The exponent 13/50 separates the two endpoint slopes at 3 and 19/2.
theorem anchor (q : ℝ) (hq : 19/2 ≤ q) : curve (log q) ≤ (13/50) * log q ∧
    (13/50) * log 3 ≤ curve (log 3) := by
  have low : (13/50) * log 3 ≤ curve (log 3) := by
    rw [curve_log (by norm_num)]
    have h := Real.log_le_log (by positivity : 0 < (3:ℝ)^13)
      (show (3:ℝ)^13 ≤ (weight 3)^50 by norm_num [weight])
    rw [Real.log_pow, Real.log_pow] at h
    norm_num only [Nat.cast_ofNat] at h
    linarith
  have high : curve (log (19/2)) ≤ (13/50)*log (19/2) := by
    rw [curve_log (by norm_num)]
    have h := Real.log_le_log (pow_pos (weight_pos (by norm_num : (1:ℝ)<19/2)) 50)
      (show (weight (19/2))^50 ≤ (19/2:ℝ)^13 by norm_num [weight])
    rw [Real.log_pow, Real.log_pow] at h
    norm_num only [Nat.cast_ofNat] at h
    linarith
  refine ⟨?_,low⟩
  simpa using extrapolate (t:=13/50) (c:=0) (Real.log_pos (by norm_num : (1:ℝ)<3))
    (Real.log_lt_log (by norm_num) (by norm_num : (3:ℝ)<19/2)) (Real.log_le_log (by norm_num) hq)
    (by simpa using low) (by simpa using high)
open Finset Real

-- Capping each summand at q costs at most d for each summand above q.
theorem cap_sum (A : Finset ℕ) (f : ℕ → ℝ) (l : ℕ) {q d : ℝ}
    (hq : 0 ≤ q) (hd : 0 ≤ d) (hf : ∀ i ∈ A, 0 ≤ f i ∧ f i ≤ q+d)
    (h : (l:ℝ)*(q+d)-d ≤ ∑ i ∈ A, f i) :
    (l:ℝ)*q ≤ ∑ i ∈ A, min (f i) q := by
  classical
  let C := A.filter (fun i => q < f i)
  have hc : ∀ i ∈ C, i ∈ A ∧ q < f i := fun i hi => mem_filter.mp hi
  have hC : C ⊆ A := filter_subset _ _
  have low : (C.card:ℝ)*q ≤ ∑ i ∈ A, min (f i) q := calc
    _ = ∑ i ∈ C, min (f i) q := by
      trans ∑ _i ∈ C, q
      · simp
      · exact sum_congr rfl fun i hi => (min_eq_right (hc i hi).2.le).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hC (fun i hi _ => le_min (hf i hi).1 hq)
  by_cases hl : l ≤ C.card
  · exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hl) hq).trans low
  have up : ∑ i ∈ A, f i ≤ (∑ i ∈ A, min (f i) q) + (C.card:ℝ)*d := calc
    _ ≤ ∑ i ∈ A, (min (f i) q + if q < f i then d else 0) := by
      apply sum_le_sum
      intro i hi
      split_ifs with hh
      · simpa [min_eq_right hh.le] using (hf i hi).2
      · simp [min_eq_left (le_of_not_gt hh)]
    _ = _ := by simp [sum_add_distrib, ← sum_filter, C]
  have hc' : (C.card:ℝ)+1 ≤ l := by exact_mod_cast (show C.card+1 ≤ l by omega)
  nlinarith only [up, h, mul_nonneg (sub_nonneg.mpr hc') hd]

-- Compare the missing odd primes A with the extra primes E. On logarithmic
-- coordinates the two chords through q and p+2 give the lower bound on A
-- and the upper bound on E. The factor 2 in the product budget costs
-- precisely the difference of the two endpoint values.
theorem log_comparison (A E : Finset ℕ) {p : ℝ} (hp : 17 ≤ p)
    (ha : ∀ i ∈ A, 3 ≤ (i:ℝ) ∧ (i:ℝ) ≤ p)
    (he : ∀ i ∈ E, p+2 ≤ (i:ℝ))
    (budget : ∑ i ∈ E, log (i:ℝ) ≤ log 2 + ∑ i ∈ A, log (i:ℝ)) :
    ∑ i ∈ E, log (weight i) ≤ (∑ i ∈ A, log (weight i)) + log (1+1/p) := by
  let q := (p+2)/2
  let Q := log q
  let B := log (p+2)
  let d := log 2
  have hq : 19/2 ≤ q := by dsimp [q]; linarith
  have qpos : 0 < Q := Real.log_pos (by linarith : 1 < q)
  have dpos : 0 < d := Real.log_pos (by norm_num)
  have hB : B = Q+d := by
    have hh : p+2=q*2 := by dsimp [q]; ring
    change log (p+2) = log q + log 2
    rw [hh,Real.log_mul (by linarith : q ≠ 0) (by norm_num)]
  let u := curve Q / Q
  let t := (curve B - curve Q) / d
  have hu : u*Q=curve Q := div_mul_cancel₀ _ qpos.ne'
  have ht : t*d=curve B-curve Q := div_mul_cancel₀ _ dpos.ne'
  have tq : t*Q+(u-t)*Q=curve Q := by rw [sub_mul,hu]; ring
  have tb : t*B+(u-t)*Q=curve B := by nth_rw 1 [hB]; rw [mul_add,sub_mul,hu,ht]; ring
  have h3 := Real.log_pos (by norm_num : (1:ℝ)<3)
  have h3q : log 3 < Q := Real.log_lt_log (by norm_num) (by linarith : 3<q)
  have qb : Q < B := by linarith
  obtain ⟨hhi,hlo⟩ := anchor q hq
  have hu' : u ≤ 13/50 := (div_le_iff₀ qpos).mpr hhi
  have hlow : u*log 3+0 ≤ curve (log 3) := by
    simpa using (mul_le_mul_of_nonneg_right hu' h3.le).trans hlo
  have hupper : curve B ≤ u*B+0 :=
    extrapolate h3 h3q qb.le hlow (by rw [hu,add_zero])
  have htu : t ≤ u := by
    apply (div_le_iff₀ dpos).mpr
    nth_rw 2 [hB] at hupper
    rw [mul_add,hu] at hupper
    linarith
  have tpos : 0 ≤ t := by
    apply div_nonneg _ dpos.le
    apply sub_nonneg.mpr
    change curve (log q) ≤ curve (log (p+2))
    rw [curve_log (by linarith),curve_log (by linarith)]
    exact Real.log_le_log (weight_pos (by linarith)) (weight_mono (by linarith) (by dsimp [q];linarith))
  have lower (i : ℕ) (hi : i ∈ A) :
      t*log i + (u-t)*min (log i) Q ≤ log (weight i) := by
    obtain ⟨h3i,hip⟩ := ha i hi
    have hi3 : log 3 ≤ log i := Real.log_le_log (by norm_num) h3i
    have hib : log i ≤ B := Real.log_le_log (by linarith) (by linarith)
    rw [← curve_log (by linarith)]
    by_cases hh : log i ≤ Q
    · rw [min_eq_left hh]
      have hh' := chord h3 hi3 hh hlow (show u*Q+0 ≤ curve Q by rw [hu,add_zero])
      linarith
    · rw [min_eq_right (le_of_not_ge hh)]
      exact chord qpos (le_of_not_ge hh) hib tq.le tb.le
  have upper (i : ℕ) (hi : i ∈ E) :
      log (weight i) ≤ t*log i + (u-t)*Q := by
    have hpi := he i hi
    rw [← curve_log (by linarith)]
    exact extrapolate qpos qb (Real.log_le_log (by linarith) hpi) tq.le tb.ge
  have lsum : (E.card:ℝ)*B ≤ ∑ i ∈ E, log i := calc
    _ = ∑ _i ∈ E, B := by simp
    _ ≤ _ := sum_le_sum fun i hi => Real.log_le_log (by linarith) (he i hi)
  have hcap := cap_sum A (fun i => log i) E.card qpos.le dpos.le
    (fun i hi => ⟨Real.log_nonneg (by linarith [(ha i hi).1]),
      hB ▸ Real.log_le_log (by linarith [(ha i hi).1]) (by linarith [(ha i hi).2])⟩)
    (by rw [← hB]; dsimp [d] at *; linarith)
  have upsum := sum_le_sum upper
  have losum := sum_le_sum lower
  simp only [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul] at upsum losum
  have hmargin : curve B - curve Q = log (1+1/p) := by
    change curve (log (p+2)) - curve (log q) = _
    rw [curve_log (by linarith),curve_log (by linarith),
      ← Real.log_div (weight_pos (by linarith)).ne' (weight_pos (by linarith)).ne']
    congr 1
    dsimp [weight,q]
    field_simp [show p ≠ 0 by linarith, show p+2 ≠ 0 by linarith]
    ring
  rw [← hmargin, ← ht]
  nlinarith only [losum, upsum, mul_nonneg tpos (sub_nonneg.mpr budget),
    mul_nonneg (sub_nonneg.mpr htu) (sub_nonneg.mpr hcap),
    (show d=log 2 from rfl)]
open Real Finset

theorem sum_parts (S T : Finset ℕ) (f : ℕ → ℝ) :
    (∑ i ∈ S \ T, f i) + (∑ i ∈ S ∩ T, f i) = ∑ i ∈ S, f i := by
  rw [← sum_union (disjoint_sdiff_inter S T), sdiff_union_inter]

theorem large_bound (F T : Finset ℕ) (p : ℕ) (hp : 17 ≤ p)
    (hf : ∀ i ∈ F, i.Prime) (ht : ∀ i ∈ T, i.Prime ∧ i ≤ p)
    (he : ∀ i ∈ F \ T, p + 2 ≤ i)
    (hn : ∏ i ∈ F, i ≤ ∏ i ∈ T, i) :
    (∏ i ∈ F, weight i) ≤ (∏ i ∈ T, weight i) * (1+1/(p:ℝ)) := by
  classical
  let L (i : ℕ) := log (i:ℝ)
  let W (i : ℕ) := log (weight i)
  let D := T \ F
  let A := D.erase 2
  let E := F \ T
  have fpos (i) (hi : i ∈ F) : 1 < (i:ℝ) := by exact_mod_cast (hf i hi).one_lt
  have tpos (i) (hi : i ∈ T) : 1 < (i:ℝ) := by exact_mod_cast (ht i hi).1.one_lt
  have raw : (∑ i ∈ F, L i) ≤ ∑ i ∈ T, L i := by
    have h : (∏ i ∈ F, (i:ℝ)) ≤ ∏ i ∈ T, (i:ℝ) := by
      have hh : ((∏ i ∈ F, i : ℕ):ℝ) ≤ ((∏ i ∈ T, i : ℕ):ℝ) := by exact_mod_cast hn
      simpa only [Nat.cast_prod] using hh
    have g := Real.log_le_log (prod_pos fun i hi => (by linarith [fpos i hi])) h
    rwa [Real.log_prod (s:=F) (f:=fun i : ℕ => (i:ℝ)) (fun i hi => by linarith [fpos i hi]),
      Real.log_prod (s:=T) (f:=fun i : ℕ => (i:ℝ)) (fun i hi => by linarith [tpos i hi])] at g
  have diff : (∑ i ∈ E, L i) ≤ ∑ i ∈ D, L i := by
    have a := sum_parts F T L
    have b := sum_parts T F L
    rw [inter_comm T F] at b
    dsimp [D,E]
    linarith
  have derase : (∑ i ∈ D, L i) ≤ log 2 + ∑ i ∈ A, L i := by
    by_cases h : 2 ∈ D
    · have hh := D.add_sum_erase L h
      simpa [L,A,hh] using hh.ge
    · simp [A,erase_eq_of_notMem h,Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)]
  have werase : (∑ i ∈ A, W i) = ∑ i ∈ D, W i := by
    by_cases h : 2 ∈ D
    · have hh := D.add_sum_erase W h
      have h2 : W 2 = 0 := by norm_num [W,weight]
      simpa [A,h2] using hh
    · simp [A,erase_eq_of_notMem h]
  have hag (i) (hi : i ∈ A) : 3 ≤ (i:ℝ) ∧ (i:ℝ) ≤ p := by
    obtain ⟨hne,hi'⟩ := mem_erase.mp hi
    obtain ⟨hpr,hmax⟩ := ht i (mem_sdiff.mp hi').1
    exact ⟨by exact_mod_cast (show 3 ≤ i by have := hpr.two_le; omega), by exact_mod_cast hmax⟩
  have cmp := log_comparison A E (p:=(p:ℝ)) (by exact_mod_cast hp) hag
    (fun i hi => by exact_mod_cast he i hi) (diff.trans derase)
  change (∑ i ∈ E, W i) ≤ (∑ i ∈ A, W i) + _ at cmp
  rw [werase] at cmp
  have full : (∑ i ∈ F, W i) ≤ (∑ i ∈ T, W i) + log (1+1/(p:ℝ)) := by
    have a := sum_parts F T W
    have b := sum_parts T F W
    rw [inter_comm T F] at b
    dsimp [D,E] at cmp
    linarith
  have wf : 0 < ∏ i ∈ F, weight i := prod_pos fun i hi => weight_pos (fpos i hi)
  have wt : 0 < ∏ i ∈ T, weight i := prod_pos fun i hi => weight_pos (tpos i hi)
  apply (Real.log_le_log_iff wf (mul_pos wt (by positivity))).mp
  rw [Real.log_mul wt.ne' (by positivity), Real.log_prod (fun i hi => (weight_pos (fpos i hi)).ne'),
    Real.log_prod (fun i hi => (weight_pos (tpos i hi)).ne')]
  exact full
open Finset

-- Bound every squarefree product below N, branching only up to its square root.
def cert : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _ => false
  | fuel+1, N, m, u, v =>
    decide (v ≤ u) &&
    (decide (2*(N-1)*v ≤ N*u) ||
      (List.range (N+1)).all (fun x => decide (m ≤ x ∧ x.Prime → 2*(x-1)*v ≤ x*u))) &&
    (List.range (N.sqrt+1)).all (fun x =>
      if m ≤ x ∧ x.Prime then cert fuel (N/x) (x+1) (u*x) (v*(2*(x-1))) else true)

theorem single_weight {x u v : ℕ} (hx : 1 ≤ x) (h : 2*(x-1)*v ≤ x*u) :
    weight (x:ℝ) * v ≤ u := by
  have h' : 2*((x:ℝ)-1)*v ≤ x*u := by simpa [Nat.cast_sub hx] using
    (show ((2*(x-1)*v:ℕ):ℝ) ≤ ((x*u:ℕ):ℝ) by exact_mod_cast h)
  have xpos : 0 < (x:ℝ) := by exact_mod_cast (by omega : 0<x)
  unfold weight
  field_simp
  linarith

-- The least factor of a product of two or more distinct primes is at most
-- its square root. Removing it updates the budget and the rational bound.
theorem cert_sound (fuel N m u v : ℕ) (hc : cert fuel N m u v = true)
    (F : Finset ℕ) (hf : ∀ x ∈ F, m ≤ x ∧ x.Prime)
    (hn : ∏ x ∈ F, x ≤ N) : (∏ x ∈ F, weight x) * v ≤ u := by
  classical
  induction fuel generalizing N m u v F with
  | zero => simp [cert] at hc
  | succ fuel ih =>
    simp only [cert, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
      List.all_eq_true] at hc
    obtain ⟨⟨hvu,hs⟩,hr⟩ := hc
    rcases F.eq_empty_or_nonempty with rfl | hF
    · simpa using (show (v:ℝ) ≤ u by exact_mod_cast hvu)
    let x := F.min' hF
    have hx : x ∈ F := F.min'_mem _
    have hxp := (hf x hx).2
    have xpos := hxp.pos
    have hxle (y) (hy : y ∈ F) : x ≤ y := F.min'_le y hy
    let G := F.erase x
    have prod_eq : x * ∏ y ∈ G, y = ∏ y ∈ F, y := mul_prod_erase _ id hx
    have wh : weight x * ∏ y ∈ G, weight y = ∏ y ∈ F, weight y :=
      mul_prod_erase _ (fun y : ℕ => weight y) hx
    have hg (y) (hy : y ∈ G) : x+1 ≤ y ∧ y.Prime := by
      obtain ⟨hne,hmem⟩ := mem_erase.mp hy
      exact ⟨by have := hxle y hmem; omega,(hf y hmem).2⟩
    rw [← prod_eq] at hn
    rw [← wh]
    rcases G.eq_empty_or_nonempty with hempty | hG
    · rw [hempty,prod_empty,mul_one] at hn ⊢
      rcases hs with hs | hs
      · have hw := weight_mono (show 0 < (x:ℝ) by exact_mod_cast xpos)
          (show (x:ℝ) ≤ N by exact_mod_cast hn)
        exact (mul_le_mul_of_nonneg_right hw (Nat.cast_nonneg v)).trans
          (single_weight (by omega) hs)
      · apply single_weight (by omega)
        have hv := hs x (List.mem_range.mpr (by omega))
        exact hv (hf x hx)
    · obtain ⟨y,hy⟩ := hG
      have hyg : y ≤ ∏ a ∈ G, a := Nat.le_of_dvd
        (prod_pos (fun a ha => (hg a ha).2.pos)) (dvd_prod_of_mem id hy)
      have xx : x*x ≤ N := (Nat.mul_le_mul_left x ((by have := hxle y (mem_of_mem_erase hy); omega : x ≤ y).trans hyg)).trans hn
      have hrec := hr x (List.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_sqrt.mpr xx)))
      simp only [if_pos (hf x hx)] at hrec
      have w := ih _ _ _ _ hrec G hg ((Nat.le_div_iff_mul_le xpos).mpr (by simpa [mul_comm] using hn))
      have rx : 0 < (x:ℝ) := by exact_mod_cast xpos
      have predx : 1 ≤ x := by omega
      push_cast [Nat.cast_sub predx] at w
      apply (le_of_mul_le_mul_right _ rx)
      unfold weight at w ⊢
      simp only [inv_eq_one_div] at w
      field_simp [rx.ne']
      nlinarith only [w]
open Finset

theorem nth_five : Nat.nth Nat.Prime 5 = 13 := by
  have h : Nat.count Nat.Prime 13 = 5 := by decide
  rw [← h]
  exact Nat.nth_count (by decide)

theorem nth_six : Nat.nth Nat.Prime 6 = 17 := by
  have h : Nat.count Nat.Prime 17 = 6 := by decide
  rw [← h]
  exact Nat.nth_count (by decide)

theorem small_bound (F : Finset ℕ) (k : ℕ) (hk : 2 ≤ k) (hk' : k ≤ 6)
    (hf : ∀ i ∈ F, i.Prime) (hn : ∏ i ∈ F, i ≤ ∏ j ∈ range k, Nat.nth Nat.Prime j) :
    (∏ i ∈ F, weight i) ≤ (∏ j ∈ range k, weight (Nat.nth Nat.Prime j)) *
      (1+1/(Nat.nth Nat.Prime (k-1):ℝ)) := by
  have hf' (i) (hi : i ∈ F) := And.intro (hf i hi).two_le (hf i hi)
  interval_cases k <;> norm_num [prod_range_succ,nth_five,weight] at hn ⊢
  · have h := cert_sound 8 6 2 16 9 (by decide +kernel) F hf' hn
    norm_num only [Nat.cast_ofNat] at h
    unfold weight at h
    linarith only [h]
  · have h := cert_sound 8 30 2 64 25 (by decide +kernel) F hf' hn
    norm_num only [Nat.cast_ofNat] at h
    unfold weight at h
    linarith only [h]
  · have h := cert_sound 8 210 2 1024 245 (by decide +kernel) F hf' hn
    norm_num only [Nat.cast_ofNat] at h
    unfold weight at h
    linarith only [h]
  · have h := cert_sound 8 2310 2 6144 847 (by decide +kernel) F hf' hn
    norm_num only [Nat.cast_ofNat] at h
    unfold weight at h
    linarith only [h]
  · have h := cert_sound 8 30030 2 24576 1859 (by decide +kernel) F hf' hn
    norm_num only [Nat.cast_ofNat] at h
    unfold weight at h
    linarith only [h]
open Finset
theorem normalized (n : ℕ) (hn : 0 < n) :
    (∏ i ∈ n.primeFactors, weight i) = (2:ℝ)^n.primeFactors.card * ((n.totient:ℝ)/n) := by
  have h := congrArg (fun r : ℚ => (r:ℝ)) (Nat.totient_eq_mul_prod_factors n)
  push_cast at h
  have e : (n.totient:ℝ) / n = ∏ i ∈ n.primeFactors, (1-(i:ℝ)⁻¹) := by
    apply (div_eq_iff (by positivity : (n:ℝ) ≠ 0)).mpr
    simpa [mul_comm] using h
  rw [e]
  simp [weight,prod_mul_distrib]

end PrimorialBound

open Finset PrimorialBound OMA.S_mo_311650 in
theorem NumberTheory.DivisorSums.TotientCriterion.comparison : OMA.R_mo_311650_R1.H2 := by
  classical
  intro n hn
  let k := s n
  let P (j : ℕ) := ∏ i ∈ range j, Nat.nth Nat.Prime i
  let T := (range k).image (Nat.nth Nat.Prime)
  let p := Nat.nth Nat.Prime (k-1)
  have pr (i : ℕ) := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i
  have inc := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have pos (j : ℕ) : 0 < P j := prod_pos fun i _ => (pr i).pos
  have mono : StrictMono P := strictMono_nat_of_lt_succ fun j => by
    change P j < ∏ i ∈ range (j+1), Nat.nth Nat.Prime i
    rw [prod_range_succ]
    exact lt_mul_of_one_lt_right (pos j) (pr j).one_lt
  have covers : n ≤ P k := Nat.sInf_mem (s := {j | n ≤ P j}) ⟨n,mono.le_apply⟩
  have hk : 2 ≤ k := by
    by_contra! h
    have h1 := covers.trans (mono.monotone (show k ≤ 1 by omega))
    have pone : P 1 = 2 := by simp [P]
    omega
  have pf (x) (hx : x ∈ T) : x.Prime := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact pr i
  have prodT : ∏ i ∈ T, i = P k := prod_image fun _ _ _ _ h => inc.injective h
  have facT : (P k).primeFactors = T := by rw [← prodT,Nat.primeFactors_prod pf]
  have sizeT : (P k).primeFactors.card = k := by
    rw [facT,show T.card = k from (card_image_of_injective _ inc.injective).trans (card_range _)]
  have sizeN := (Nat.le_of_dvd (show 0 < n by omega) (Nat.prod_primeFactors_dvd n)).trans covers
  have bound : (∏ i ∈ n.primeFactors, weight i) ≤ (∏ i ∈ T, weight i) * (1+1/(p:ℝ)) := by
    by_cases hsmall : k ≤ 6
    · have hh := small_bound n.primeFactors k hk hsmall (fun _ => Nat.prime_of_mem_primeFactors) sizeN
      simpa only [T,prod_image (fun _ _ _ _ h => inc.injective h)] using hh
    have h17 : 17 ≤ p := by
      rw [← nth_six]
      exact inc.monotone (by omega : 6 ≤ k-1)
    have hppr : p.Prime := pr _
    apply large_bound n.primeFactors T p h17 (fun _ => Nat.prime_of_mem_primeFactors)
    · intro x hx
      refine ⟨pf x hx,?_⟩
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      exact inc.monotone (by have := mem_range.mp hi; omega)
    · intro x hx
      obtain ⟨hxf,hxt⟩ := mem_sdiff.mp hx
      have hpr := Nat.prime_of_mem_primeFactors hxf
      have hgt : p < x := by
        by_contra! h
        apply hxt
        have eqx := Nat.nth_count hpr
        have hi : Nat.count Nat.Prime x ≤ k-1 := inc.le_iff_le.mp (by rw [eqx]; exact h)
        exact mem_image.mpr ⟨_,mem_range.mpr (by omega),eqx⟩
      obtain ⟨a,ha⟩ := hppr.odd_of_ne_two (by omega)
      obtain ⟨b,hb⟩ := hpr.odd_of_ne_two (by omega)
      omega
    · simpa only [prodT] using sizeN
  rw [← facT,normalized _ (by omega), normalized _ (pos k),sizeT] at bound
  change (n.totient:ℝ)/n ≤ (2:ℝ)^((k:ℤ)-n.primeFactors.card) *
    (((P k).totient:ℝ)/P k*(1+1/(p:ℝ)))
  rw [zpow_sub₀ (by norm_num : (2:ℝ) ≠ 0),zpow_natCast,zpow_natCast]
  apply (le_of_mul_le_mul_left _ (pow_pos (by norm_num : (0:ℝ)<2) n.primeFactors.card))
  calc
    _ ≤ _ := bound
    _ = _ := by field_simp


namespace NumberTheory.DivisorSums.TotientCriterion

open Finset OMA.S_mo_311650

/-- The quantitative primorial estimate sufficient for the full conjecture. -/
def PrimorialMargin : Prop :=
  let P := fun k : ℕ => ∏ i ∈ range k, Nat.nth Nat.Prime i
  let M := fun n : ℕ => Real.exp Real.eulerMascheroniConstant * Real.log (Real.log n)
  ∀ k : ℕ, 2 ≤ k →
    ((P k).totient : ℝ) / P k * (1 + 1 / (Nat.nth Nat.Prime (k-1) : ℝ)) * M (P k) < 1

/-- Specialize the proposed bound to an exact primorial. -/
theorem primorial_of_bound (h : ∀ n : ℕ, 2 < n →
    (Nat.totient n : ℝ) < n * (2 : ℝ) ^ ((s n : ℤ) - n.primeFactors.card) /
      (Real.exp Real.eulerMascheroniConstant * Real.log (Real.log n))) :
    let P := fun k : ℕ => ∏ i ∈ range k, Nat.nth Nat.Prime i
    ∀ k : ℕ, 2 ≤ k → ((P k).totient : ℝ) / P k *
      (Real.exp Real.eulerMascheroniConstant * Real.log (Real.log (P k))) < 1 := by
  intro P k hk
  let M (n : ℕ) := Real.exp Real.eulerMascheroniConstant * Real.log (Real.log n)
  have pr (i : ℕ) := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i
  have inc := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have pos (k : ℕ) : 0 < P k := prod_pos (fun i _ => (pr i).pos)
  have mono : StrictMono P := strictMono_nat_of_lt_succ fun k => by
    change P k < ∏ i ∈ range (k+1), Nat.nth Nat.Prime i
    rw [prod_range_succ]
    exact lt_mul_of_one_lt_right (pos k) (pr k).one_lt
  have covers (n : ℕ) : n ≤ P (s n) :=
    Nat.sInf_mem (s := {k | n ≤ P k}) ⟨n,mono.le_apply⟩
  have index (k : ℕ) : s (P k)=k := le_antisymm
    (Nat.sInf_le (s:={j | P k≤P j}) (show P k ≤ P k from le_rfl)) (mono.le_iff_le.mp (covers (P k)))
  have card (k : ℕ) : (P k).primeFactors.card=k := by
    let T := (range k).image (Nat.nth Nat.Prime)
    have pf : ∀ p∈T,p.Prime := by
      intro p hp; obtain ⟨i,_,rfl⟩ := mem_image.mp hp; exact pr i
    have eq : ∏ p∈T,p=P k := prod_image (fun _ _ _ _ h => inc.injective h)
    rw [←eq,Nat.primeFactors_prod pf,card_image_of_injective _ inc.injective,card_range]
  have one : P 1 = 2 := by simp [P,Nat.nth_prime_zero_eq_two]
  have large (k : ℕ) (hk : 2≤k) : 2<P k := one ▸ mono (show 1<k by omega)
  have mpos (n : ℕ) (hn : 2<n) : 0<M n := by
    apply mul_pos (Real.exp_pos _) (Real.log_pos _)
    apply (Real.lt_log_iff_exp_lt (by positivity : (0:ℝ)<n)).mpr
    exact Real.exp_one_lt_three.trans_le (by exact_mod_cast (show 3≤n by omega))
  have hd := h (P k) (large k hk)
  rw [index, card, sub_self, zpow_zero, mul_one] at hd
  have hm := (lt_div_iff₀ (mpos (P k) (large k hk))).mp hd
  rw [div_mul_eq_mul_div]
  exact (div_lt_one (by exact_mod_cast pos k : (0:ℝ) < P k)).mpr hm

/-- Separation of the analytic margin from the arithmetic comparison. -/
theorem of_primorial_margin (hm : PrimorialMargin) :
    RiemannHypothesis ↔ ∀ n : ℕ, 2 < n →
    (Nat.totient n : ℝ) < n * (2 : ℝ) ^ ((s n : ℤ) - n.primeFactors.card) /
      (Real.exp Real.eulerMascheroniConstant * Real.log (Real.log n)) := by
  refine OMA.R_mo_311650_R1.main ?_ comparison
  exact ⟨fun _ => hm, fun _ => riemannHypothesis⟩

#print axioms comparison
#print axioms primorial_of_bound
#print axioms of_primorial_margin

end NumberTheory.DivisorSums.TotientCriterion

namespace NumberTheory.DivisorSums.TotientCriterion

open Real Finset Filter Topology MeasureTheory
noncomputable section

/-- The coarse comparison already fails at 165. -/
theorem obstruction : (16 / 35 : ℚ) < 16 / 33 := by norm_num

/-- The logarithmic cost of pairing omitted and replacement primes. -/
theorem pairing_bound {ι : Type*} (s : Finset ι) (cost loss : ι → ℝ) (x : ℝ)
    (hx : 2 < x) (budget : ∑ i ∈ s, cost i ≤ log 2)
    (pair : ∀ i ∈ s, loss i ≤ 2 / (x - 2) * cost i) :
    log 2 + ∑ i ∈ s, loss i ≤ log 2 + 2 * log 2 / (x - 2) := by
  have hh := sum_le_sum pair
  rw [← mul_sum] at hh
  have hh' := hh.trans (mul_le_mul_of_nonneg_left budget
    (div_nonneg (by norm_num : (0 : ℝ) ≤ 2) (by linarith : 0 ≤ x - 2)))
  rw [div_mul_eq_mul_div] at hh'
  exact add_le_add le_rfl hh'

/-- Count coprime residues and compare the two actual totient ratios. -/
theorem totient_counterexample :
    2 * 3 * 5 < 165 ∧ 165 ≤ 2 * 3 * 5 * 7 ∧
    (165 : ℕ).primeFactors.card = 3 ∧
    2 ^ (4 - (165 : ℕ).primeFactors.card) * ((210 : ℕ).totient : ℚ) / 210 <
      ((165 : ℕ).totient : ℚ) / 165 := by
  have h : (165 : ℕ).primeFactors.card = 3 := by
    rw [show (165 : ℕ) = 3 * (5 * 11) by decide, Nat.primeFactors_mul (by decide) (by decide),
        Nat.primeFactors_mul (by decide) (by decide), (by decide : Nat.Prime 3).primeFactors,
        (by decide : Nat.Prime 5).primeFactors, (by decide : Nat.Prime 11).primeFactors]
    decide
  have h₁ : (165 : ℕ).totient = 80 := by
    rw [show (165 : ℕ) = 3 * (5 * 11) by decide, Nat.totient_mul (by decide),
        Nat.totient_mul (by decide), Nat.totient_prime (by decide : Nat.Prime 3),
        Nat.totient_prime (by decide : Nat.Prime 5), Nat.totient_prime (by decide : Nat.Prime 11)]
  have h₂ : (210 : ℕ).totient = 48 := by
    rw [show (210 : ℕ) = 2 * (3 * (5 * 7)) by decide, Nat.totient_mul (by decide),
        Nat.totient_mul (by decide), Nat.totient_mul (by decide),
        Nat.totient_prime (by decide : Nat.Prime 2), Nat.totient_prime (by decide : Nat.Prime 3),
        Nat.totient_prime (by decide : Nat.Prime 5), Nat.totient_prime (by decide : Nat.Prime 7)]
  norm_num [h, h₁, h₂]

#print axioms obstruction
#print axioms pairing_bound
#print axioms totient_counterexample

end
end NumberTheory.DivisorSums.TotientCriterion

/-! A quantitative Nicolas inequality. The estimate for the zero term is
Robin's weighted integral bound in the Lean development by @kimihiro64,
ported by Sky. Retaining the even powers of primes in the tail supplies
the extra margin required by the totient comparison. -/

namespace NumberTheory.DivisorSums.TotientCriterion
open Real Finset Robin1984 MeasureTheory Set

set_option autoImplicit false
set_option maxHeartbeats 1800000

private theorem log_line {u : ℝ} (hu : 0 < u) :
    log u < u / 100 + 4 := by
  have a := log_le_sub_one_of_pos (show 0 < u / 100 by positivity)
  rw [Real.log_div hu.ne' (by norm_num : (100 : ℝ) ≠ 0)] at a
  have b := Real.log_le_log (by norm_num : (0 : ℝ) < 100) (by norm_num : (100 : ℝ) ≤ 2^7)
  rw [Real.log_pow] at b
  norm_num at b
  linarith [Real.log_two_lt_d9]

private theorem psi_lower {s : ℝ} (hs : 100 ≤ s) :
    (3/5 : ℝ) * s ≤ Chebyshev.psi s := by
  apply le_trans _ (Chebyshev.psi_ge' (by linarith : 0 ≤ s))
  nlinarith [log_line (u := s+2) (by linarith), robin_log_two_lower]

/-- Every power contributing to ψ(√t) has its square among the
non-prime prime powers in ψ(t). -/
theorem even_powers {t : ℝ} (ht : 2 ≤ t) :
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

private theorem reserve {x : ℝ} (hx : 10000 ≤ x) :
    3 / 5 * √x / (x * log x) ≤ nicolasPrimePowerTail x := by
  have hx1 : 1 < x := by linarith
  have hx3 : 3 ≤ x := by linarith
  have hs : (100 : ℝ) ≤ √x := by
    rw [Real.le_sqrt (by norm_num) (by linarith)]
    norm_num
    exact hx
  have hw := integrableOn_robinRealWeight (n := 1) le_rfl hx1
  have hi := nicolasPrimePowerIntegrand_integrableOn_Ioi_three.mono_set
      (Set.Ioi_subset_Ioi hx3)
  have h : ∫ t in Ioi x, (3 / 5 * √x) * robinRealWeight 1 t ∂volume ≤
      nicolasPrimePowerTail x := by
    apply setIntegral_mono_on (hw.const_mul _) hi measurableSet_Ioi
    intro t ht
    have hxt : x < t := ht
    rw [robinRealWeight_one_eq_nicolasTailKernel (hx1.trans hxt)]
    exact mul_le_mul_of_nonneg_right
      ((psi_lower hs).trans ((Chebyshev.psi_mono (Real.sqrt_le_sqrt hxt.le)).trans
        (even_powers (by linarith)))) (nicolasTailKernel_nonneg (by linarith))
  rw [integral_const_mul, integral_robinRealWeight le_rfl hx1, Nat.cast_one,
    Real.rpow_neg (by linarith : 0 ≤ x), Real.rpow_one, ← mul_inv] at h
  exact h

theorem zero_term {x : ℝ} (hx : 10000 ≤ x) :
    robinPsiWeightedErrorScalar 1 x ≤ 1 / 10 * √x / (x * log x) := by
  have hx0 : 0 < x := by linarith
  have hl : 6 ≤ log x := by
    have h := log_le_log (by norm_num : (0 : ℝ) < 2^10) (show (2 : ℝ)^10 ≤ x by norm_num; linarith)
    rw [Real.log_pow] at h
    norm_num at h
    linarith [robin_log_two_lower]
  have hl0 : 0 < log x := by linarith
  have hr : x ^ ((1/2:ℝ) - 1) = √x / x := by
    rw [Real.rpow_sub hx0, Real.rpow_one, Real.sqrt_eq_rpow]
  have haux : 1 + (log x)⁻¹ + 4 * ((log x)^2)⁻¹ ≤ 2 := by
    field_simp
    nlinarith
  unfold robinPsiWeightedErrorScalar
  norm_num only [Nat.cast_one, Nat.reduceMul, Nat.reduceSub, one_mul]
  norm_num at hr
  rw [hr]
  apply le_trans (mul_le_mul_of_nonneg_right robin_zero_constant_le_one_twentieth
    (by positivity))
  apply le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left haux (by positivity : 0 ≤ √x / x * (log x)⁻¹))
    (by norm_num : (0 : ℝ) ≤ 1/20))
  exact le_of_eq (by field_simp; ring)

theorem large_cutoff (rh : RiemannHypothesis) {x : ℝ} (hx : 10000 ≤ x) :
    nicolasFunction x * (1 + 1 / x) < 1 := by
  have hx3 : 3 ≤ x := by linarith
  have hx2 : 2 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  have hs : (100 : ℝ) ≤ √x := by
    rw [Real.le_sqrt (by norm_num) hx0.le]
    norm_num
    exact hx
  have ht : log x < √x / 10 := by
    have q := log_line (u := √x) (by positivity)
    rw [Real.log_sqrt hx0.le] at q
    linarith
  have hJ : nicolasJ x = robinPsiWeightedErrorIntegral 1 x := by
    unfold nicolasJ robinPsiWeightedErrorIntegral nicolasPsiError
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht'
    have hxt : x < t := ht'
    dsimp only
    rw [robinRealWeight_one_eq_nicolasTailKernel (by linarith : 1 < t)]
  have eqn := nicolasJ_eq_K_add_primePowerTail
    (nicolasThetaTail_integrableOn_Ioi_two.mono_set (Set.Ioi_subset_Ioi hx2))
    (nicolasPsiTail_integrableOn_Ioi_three.mono_set (Set.Ioi_subset_Ioi hx3))
  have hj := (robinPsiWeightedErrorIntegral_bounds_all rh (n := 1) le_rfl hx2).2.trans
    (zero_term hx)
  rw [← hJ, eqn] at hj
  have hlt : 4 / x + 1 / x + 1 / 10 * √x / (x * log x) <
      3 / 5 * √x / (x * log x) := by
    have hl : 0 < log x := log_pos (by linarith)
    field_simp
    linarith
  have hf : 0 < nicolasFunction x := by
    unfold nicolasFunction
    exact mul_pos (mul_pos (exp_pos _) (log_pos (one_lt_chebyshevTheta_of_three_le hx3)))
      (nicolasMertensProduct_pos _)
  have hg : 0 < 1 + 1 / x := by positivity
  apply (Real.log_neg_iff (mul_pos hf hg)).mp
  rw [Real.log_mul hf.ne' hg.ne']
  change nicolasLogMertensOscillation x + _ < 0
  linarith [nicolasLogMertensOscillation_le_K_add_four_div hx3, reserve hx, log_le_sub_one_of_pos hg]

end NumberTheory.DivisorSums.TotientCriterion

/-! An integer certificate for the first 10,000 cutoffs in Nicolas's product.
The exponential lower bound uses nineteen squarings with downward rounding. -/
namespace NumberTheory.DivisorSums.TotientCriterion

open Real Finset Robin1984

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

def scale : ℕ := 1000000000000

def rounds : ℕ → ℕ → ℕ
  | 0, a => a
  | k+1, a => let u := rounds k a; u * u / scale

def certificate (n D Q : ℕ) : Bool :=
  let a := scale + (scale * D * n * 1000) / (2^19 * 1785 * Q * (n+1))
  D < 2 ^ ((100000 * rounds 19 a) / (69315 * scale))

def scan : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => true
  | k+1, n, D, Q =>
    if Nat.gcd n D = 1 then
      certificate n (D*n) (Q*(n-1)) && scan k (n+1) (D*n) (Q*(n-1))
    else scan k (n+1) D Q

set_option maxHeartbeats 6000000 in
theorem checked : scan 9998 3 2 1 = true := by decide +kernel

private theorem gamma_estimate : exp eulerMascheroniConstant < (1785 : ℝ) / 1000 := by
  have h := Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' 256
  change eulerMascheroniConstant < (harmonic 256 : ℝ) - log 256 at h
  rw [show (256 : ℝ) = 2^8 by norm_num, Real.log_pow] at h
  norm_num at h
  have hl := robinLogLower_le_log (q := 1785/1000) (by norm_num) 6
  norm_num [robinLogLower, Rat.logSeriesLower, Finset.sum_range_succ] at hl
  apply (Real.lt_log_iff_exp_lt (by norm_num : (0:ℝ) < 1785 / 1000)).mp
  linarith [robin_harmonic_256_upper, robin_log_two_lower]

private theorem hs : (0:ℝ) < scale := by norm_num [scale]

private theorem round_bound (k a : ℕ) (z : ℝ) (h : (a:ℝ) / scale ≤ exp z) :
    (rounds k a:ℝ) / scale ≤ exp ((2:ℝ)^k * z) := by
  have spos := hs
  induction k with
  | zero => simpa [rounds]
  | succ k ih =>
    have he : (rounds (k+1) a : ℝ) * scale ≤ (rounds k a:ℝ) * rounds k a := by
      exact_mod_cast Nat.div_mul_le_self (rounds k a * rounds k a) scale
    rw [pow_succ, mul_comm _ 2, mul_assoc, two_mul, Real.exp_add]
    apply le_trans _ (mul_self_le_mul_self (by positivity) ih)
    field_simp
    simpa only [pow_two] using he

/-- A bound by a power of two controls the first logarithm.
A rounded exponential lower bound handles the second logarithm. -/
theorem certificate_sound {n D Q : ℕ} (hn : 0 < n) (hd : 1 < D) (hq : 0 < Q)
    (good : certificate n D Q = true) :
    exp eulerMascheroniConstant * log (log (D:ℝ)) * ((Q:ℝ) / D) * (1 + 1 / (n:ℝ)) < 1 := by
  let a := scale + (scale * D * n * 1000) / (2^19 * 1785 * Q * (n+1))
  let y : ℝ := ((D:ℝ) * n * 1000) / (1785 * Q * (n+1 : ℝ))
  have spos := hs
  have hD : (1:ℝ) < D := by exact_mod_cast hd
  have hy : 0 < y := by unfold y; positivity
  have hdiv : (((scale * D * n * 1000 / (2^19 * 1785 * Q * (n+1)):ℕ):ℝ)) *
      (2^19 * 1785 * (Q:ℝ) * (n+1:ℝ)) ≤ (scale:ℝ) * D * n * 1000 := by
    exact_mod_cast Nat.div_mul_le_self (scale * D * n * 1000) (2^19 * 1785 * Q * (n+1))
  have ha : (a:ℝ) / scale ≤ exp (y / 2^19) := by
    apply le_trans _ (Real.add_one_le_exp _)
    unfold a y
    rw [Nat.cast_add, add_div, div_self spos.ne', add_comm]
    apply add_le_add_left
    field_simp
    linarith
  have ht := round_bound 19 a _ ha
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ)^19 ≠ 0)] at ht
  let b := (100000 * rounds 19 a) / (69315 * scale)
  have hbits : D < 2^b := of_decide_eq_true good
  have hbits' : (b:ℝ) * (69315 * scale) ≤ 100000 * (rounds 19 a:ℝ) := by
    exact_mod_cast Nat.div_mul_le_self (100000 * rounds 19 a) (69315 * scale)
  have hl : log (log (D:ℝ)) < y := by
    apply (Real.log_lt_iff_lt_exp (log_pos hD)).mpr
    have hup : (D:ℝ) < (2:ℝ)^b := by exact_mod_cast hbits
    apply lt_of_lt_of_le (Real.log_lt_log (by positivity) hup)
    rw [Real.log_pow]
    calc
      _ ≤ (b:ℝ) * (69315 / 100000) :=
        mul_le_mul_of_nonneg_left (by linarith [Real.log_two_lt_d9]) (by positivity)
      _ ≤ (rounds 19 a:ℝ) / scale := by field_simp; linarith
      _ ≤ _ := ht
  have hp := (mul_lt_mul_of_pos_left hl (exp_pos eulerMascheroniConstant)).trans
    (mul_lt_mul_of_pos_right gamma_estimate hy)
  apply lt_of_lt_of_eq (mul_lt_mul_of_pos_right
    (mul_lt_mul_of_pos_right hp (by positivity : 0 < (Q:ℝ) / D))
    (by positivity : 0 < 1 + 1 / (n:ℝ)))
  unfold y
  field_simp

def denominator (n : ℕ) := ∏ p ∈ n.primesLE, p
def numerator (n : ℕ) := ∏ p ∈ n.primesLE, (p - 1)

theorem denominator_pos (n : ℕ) : 0 < denominator n :=
  prod_pos (fun _ hp => (Nat.mem_primesLE.mp hp).2.pos)

theorem denominator_gt {n : ℕ} (hn : 2 ≤ n) : 1 < denominator n := by
  have ht : 2 ∣ denominator n :=
    Finset.dvd_prod_of_mem (fun p : ℕ => p) (Nat.mem_primesLE.mpr ⟨hn, Nat.prime_two⟩)
  exact Nat.le_of_dvd (denominator_pos n) ht

theorem numerator_pos (n : ℕ) : 0 < numerator n :=
  prod_pos (fun _ hp => Nat.sub_pos_of_lt (Nat.mem_primesLE.mp hp).2.one_lt)

private theorem detect {j : ℕ} (hj : 2 ≤ j) :
    (j+1).gcd (denominator j) = 1 ↔ Nat.Prime (j+1) := by
  rw [← Nat.coprime_iff_gcd_eq_one]
  unfold denominator
  rw [Nat.coprime_prod_right_iff]
  constructor
  · intro h
    by_contra hn
    let p := (j+1).minFac
    have hp : p.Prime := Nat.minFac_prime (by omega)
    have hpd : p ∣ j+1 := Nat.minFac_dvd _
    have hpj : p ≤ j := by
      have he : p ≠ j+1 := by rintro e; exact hn (e ▸ hp)
      have := Nat.le_of_dvd (by omega) hpd
      omega
    exact hp.ne_one (Nat.eq_one_of_dvd_coprimes (h p (Nat.mem_primesLE.mpr ⟨hpj,hp⟩))
      hpd (dvd_refl p))
  · intro hp p h
    rw [hp.coprime_iff_not_dvd]
    exact Nat.not_dvd_of_pos_of_lt (Nat.mem_primesLE.mp h).2.pos
      (Nat.lt_succ_of_le (Nat.mem_primesLE.mp h).1)

theorem scan_sound (k j : ℕ) (hj : 2 ≤ j)
    (h : scan k (j+1) (denominator j) (numerator j) = true)
    (p : ℕ) (lo : j < p) (hi : p ≤ j + k) (hp : p.Prime) :
    certificate p (denominator p) (numerator p) = true := by
  induction k generalizing j with
  | zero => omega
  | succ k ih =>
    rw [scan] at h
    have hnot : j+1 ∉ j.primesLE := fun h => by
      have := (Nat.mem_primesLE.mp h).1; omega
    by_cases hn : Nat.Prime (j+1)
    · rw [ite_eq_left ((detect hj).mpr hn), Bool.and_eq_true] at h
      have hd : denominator (j+1) = denominator j * (j+1) := by
        rw [denominator, Nat.primesLE_succ, ite_eq_left hn, prod_insert hnot, mul_comm]; rfl
      have hq : numerator (j+1) = numerator j * (j+1-1) := by
        rw [numerator, Nat.primesLE_succ, ite_eq_left hn, prod_insert hnot, mul_comm]; rfl
      rw [← hd, ← hq] at h
      by_cases he : p = j+1
      · subst p; exact h.1
      exact ih (j+1) (by omega) h.2 (by omega) (by omega)
    · rw [ite_eq_right (mt (detect hj).mp hn)] at h
      have ne : p ≠ j+1 := by rintro rfl; contradiction
      apply ih (j+1) (by omega) _ (by omega) (by omega)
      simpa only [denominator, numerator, Nat.primesLE_succ, ite_eq_right hn] using h

theorem theta_log (p : ℕ) : Chebyshev.theta p = log (denominator p) := by
  rw [Chebyshev.theta, Nat.floor_natCast, ← Nat.primesLE_eq_filter_Ioc_zero,
    denominator, Nat.cast_prod, Real.log_prod]
  intro i hi
  exact_mod_cast (Nat.mem_primesLE.mp hi).2.ne_zero

theorem mertens_fraction (p : ℕ) :
    nicolasMertensProduct p = (numerator p:ℝ) / denominator p := by
  rw [nicolasMertensProduct, Chebyshev.mertensProduct, Nat.floor_natCast, numerator,
    denominator, Nat.cast_prod, Nat.cast_prod, ← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro i hi
  have h := (Nat.mem_primesLE.mp hi).2
  rw [Nat.cast_sub h.one_le, Nat.cast_one, sub_div, div_self (by exact_mod_cast h.ne_zero : (i:ℝ) ≠ 0)]

end NumberTheory.DivisorSums.TotientCriterion

namespace NumberTheory.DivisorSums.TotientCriterion
open Real Finset Robin1984

theorem small_cutoff
    {p : ℕ} (hp : p.Prime) (lo : 3 ≤ p) (hi : p ≤ 10000) :
    nicolasFunction p * (1 + 1 / (p:ℝ)) < 1 := by
  have base : scan 9998 (2+1) (denominator 2) (numerator 2) = true := by
    rw [show denominator 2 = 2 by decide, show numerator 2 = 1 by decide]
    exact checked
  have a := scan_sound 9998 2 le_rfl base p lo hi hp
  rw [nicolasFunction, theta_log, mertens_fraction]
  exact certificate_sound hp.pos (denominator_gt (by omega : 2 ≤ p)) (numerator_pos p) a

theorem product_bound (rh : RiemannHypothesis)
    (k : ℕ) (hk : 2 ≤ k) :
    let P := ∏ i ∈ range k, Nat.nth Nat.Prime i
    (P.totient:ℝ) / P * (1 + 1 / (Nat.nth Nat.Prime (k-1) : ℝ)) *
      (exp Real.eulerMascheroniConstant * log (log (P:ℝ))) < 1 := by
  intro P
  let p := Nat.nth Nat.Prime (k-1)
  have pr (i : ℕ) : (Nat.nth Nat.Prime i).Prime :=
    Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i
  have inc := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have hp : p.Prime := pr _
  have lo : 3 ≤ p := by
    have h := inc (show 0 < k-1 by omega)
    rw [Nat.nth_prime_zero_eq_two] at h
    exact h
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
  have dp : denominator p = P := by
    rw [denominator, primes, prod_image (fun _ _ _ _ h => inc.injective h)]
  have fp : P.primeFactors = p.primesLE := by
    rw [← dp, denominator, Nat.primeFactors_prod (fun q h => (Nat.mem_primesLE.mp h).2)]
  have hP : 0 < P := dp ▸ denominator_pos p
  have mf : nicolasMertensProduct p = (P.totient:ℝ) / P := by
    have h := congrArg (fun r : ℚ => (r:ℝ)) (Nat.totient_eq_mul_prod_factors P)
    push_cast at h
    rw [nicolasMertensProduct, Chebyshev.mertensProduct, Nat.floor_natCast, ← fp]
    symm
    apply (div_eq_iff (by positivity : (P:ℝ) ≠ 0)).mpr
    simpa [mul_comm] using h
  have result : nicolasFunction p * (1 + 1 / (p:ℝ)) < 1 := by
    by_cases hs : p ≤ 10000
    · exact small_cutoff hp lo hs
    · exact large_cutoff rh (by exact_mod_cast le_of_not_ge hs : (10000 : ℝ) ≤ p)
  rw [nicolasFunction, theta_log, dp, mf] at result
  convert result using 1
  unfold p
  ring

end NumberTheory.DivisorSums.TotientCriterion

namespace NumberTheory.DivisorSums.TotientCriterion

open OMA.S_mo_311650

/-- The quantitative form needed at every primorial from six onward. -/
theorem quantitative_margin (rh : RiemannHypothesis) : PrimorialMargin :=
  product_bound rh

/-- The forward direction uses only the displayed hypothesis. -/
theorem totient_bound (rh : RiemannHypothesis) : ∀ n : ℕ, 2 < n →
    (Nat.totient n : ℝ) < n * (2 : ℝ) ^ ((s n : ℤ) - n.primeFactors.card) /
      (Real.exp Real.eulerMascheroniConstant * Real.log (Real.log n)) := by
  exact (OMA.R_mo_311650_R1.main ⟨quantitative_margin, fun _ => rh⟩ comparison).mp rh

/-- For the reverse implication the imported RH theorem suffices. -/
theorem solution : RiemannHypothesis ↔ ∀ n : ℕ, 2 < n →
    (Nat.totient n : ℝ) < n * (2 : ℝ) ^ ((s n : ℤ) - n.primeFactors.card) /
      (Real.exp Real.eulerMascheroniConstant * Real.log (Real.log n)) :=
  ⟨totient_bound, fun _ => riemannHypothesis⟩

#print axioms quantitative_margin
#print axioms totient_bound
#print axioms solution

end NumberTheory.DivisorSums.TotientCriterion
