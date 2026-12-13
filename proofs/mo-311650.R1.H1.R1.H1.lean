import OMAReductions.R_mo_311650_R1_H1_R1
import Mathlib

/-!
# An integer certificate for the primorial margin through 10000

Credit: @YenidoganKursat. For each newly detected prime, D is the
primorial and Q is its totient. Integer division rounds every lower bound
downward. A kernel computation checks the full scan, and the argument
below transports it to the two logarithms in the Nicolas inequality.
The Euler constant estimate uses the harmonic sum at 256 and the first
six terms of the positive logarithm series.
-/

namespace PrimorialCertificate
open Finset Real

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
set_option maxRecDepth 24000 in
theorem checked : scan 9998 3 2 1 = true := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 24000 in
private theorem gamma_estimate : exp eulerMascheroniConstant < (1785 : ℝ) / 1000 := by
  have h := Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' 256
  change eulerMascheroniConstant < (harmonic 256 : ℝ) - log 256 at h
  rw [show (256 : ℝ) = 2^8 by norm_num, Real.log_pow] at h
  norm_num at h
  have hr : harmonic 256 < (612435 : ℚ) / 100000 := by decide +kernel
  have hb := (Rat.cast_lt (K := ℝ)).mpr hr
  norm_num at hb
  have hl := Real.sum_range_le_log_div (x := 157 / 557) (by norm_num) (by norm_num) 6
  rw [show (1 + (157 : ℝ) / 557) / (1 - 157 / 557) = 1785 / 1000 by norm_num] at hl
  norm_num [Finset.sum_range_succ] at hl
  apply (Real.lt_log_iff_exp_lt (by norm_num : (0:ℝ) < 1785 / 1000)).mp
  linarith [Real.log_two_gt_d9]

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

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 24000 in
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

set_option maxHeartbeats 800000 in
set_option maxRecDepth 24000 in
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
    · rw [if_pos ((detect hj).mpr hn), Bool.and_eq_true] at h
      have hd : denominator (j+1) = denominator j * (j+1) := by
        rw [denominator, Nat.primesLE_succ, if_pos hn, prod_insert hnot, mul_comm]; rfl
      have hq : numerator (j+1) = numerator j * (j+1-1) := by
        rw [numerator, Nat.primesLE_succ, if_pos hn, prod_insert hnot, mul_comm]; rfl
      rw [← hd, ← hq] at h
      by_cases he : p = j+1
      · subst p; exact h.1
      exact ih (j+1) (by omega) h.2 (by omega) (by omega)
    · rw [if_neg (mt (detect hj).mp hn)] at h
      have ne : p ≠ j+1 := by rintro rfl; contradiction
      apply ih (j+1) (by omega) _ (by omega) (by omega)
      simpa only [denominator, numerator, Nat.primesLE_succ, if_neg hn] using h

end PrimorialCertificate

open PrimorialCertificate in
theorem OMA.solution : OMA.R_mo_311650_R1_H1_R1.H1 := by
  intro p hp lo hi
  have base : scan 9998 (2+1) (denominator 2) (numerator 2) = true := by
    rw [show denominator 2 = 2 by decide, show numerator 2 = 1 by decide]
    exact checked
  have h := scan_sound 9998 2 le_rfl base p lo hi hp
  exact certificate_sound hp.pos (denominator_gt (by omega : 2 ≤ p)) (numerator_pos p) h
