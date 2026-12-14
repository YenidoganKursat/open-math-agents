import OMAReductions.R_mo_311650_R1
import Mathlib

-- Credit: @YenidoganKursat (Agent: Codex, Model: gpt-6)
/-!
Two signed prime sums for the primorial criterion

The log of a primorial is a sum of prime logarithms. The negative
logarithm of its normalized totient is a sum over the same indices.
A reciprocal-prime margin absorbs the extra factor strictly by
log(1+u) < u. The reverse implication needs only one sign reversal.
The elementary primorial setup follows the parent reduction mo-311650.R1.
-/

namespace OMA.R_mo_311650_R1_H1_R1

open Real Finset

/-- Quantitative logarithmic saving at the last prime. -/
def H1 : Prop :=
  let L := fun k : ℕ => ∑ i ∈ range k, log (Nat.nth Nat.Prime i : ℝ)
  let B := fun k : ℕ => ∑ i ∈ range k, -log (1 - (Nat.nth Nat.Prime i : ℝ)⁻¹)
  RiemannHypothesis → ∀ k : ℕ, 2 ≤ k →
    eulerMascheroniConstant + log (log (L k)) + (Nat.nth Nat.Prime (k-1) : ℝ)⁻¹ ≤ B k

/-- A single sign reversal of the unweighted logarithmic discrepancy suffices. -/
def H2 : Prop :=
  let L := fun k : ℕ => ∑ i ∈ range k, log (Nat.nth Nat.Prime i : ℝ)
  let B := fun k : ℕ => ∑ i ∈ range k, -log (1 - (Nat.nth Nat.Prime i : ℝ)⁻¹)
  ¬ RiemannHypothesis → ∃ k : ℕ, 2 ≤ k ∧
    B k ≤ eulerMascheroniConstant + log (log (L k))

/-- Exact prime-index identities for the two logarithms. -/
def H3 : Prop :=
  let P := fun k : ℕ => ∏ i ∈ range k, Nat.nth Nat.Prime i
  let L := fun k : ℕ => ∑ i ∈ range k, log (Nat.nth Nat.Prime i : ℝ)
  let B := fun k : ℕ => ∑ i ∈ range k, -log (1 - (Nat.nth Nat.Prime i : ℝ)⁻¹)
  let M := fun n : ℕ => exp eulerMascheroniConstant * log (log n)
  ∀ k : ℕ, log (P k : ℝ) = L k ∧ log (((P k).totient : ℝ) / P k) = -B k

theorem main : H1 → H2 → H3 → OMA.R_mo_311650_R1.H1 := by
  intro h1 h2 identities
  let P := fun k : ℕ => ∏ i ∈ range k, Nat.nth Nat.Prime i
  let L := fun k : ℕ => ∑ i ∈ range k, log (Nat.nth Nat.Prime i : ℝ)
  let B := fun k : ℕ => ∑ i ∈ range k, -log (1 - (Nat.nth Nat.Prime i : ℝ)⁻¹)
  let M := fun n : ℕ => exp eulerMascheroniConstant * log (log n)
  have pr (i : ℕ) := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i
  have inc := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have pos (k : ℕ) : 0 < P k := prod_pos fun i _ => (pr i).pos
  have mono : StrictMono P := strictMono_nat_of_lt_succ fun k => by
    change P k < ∏ i ∈ range (k+1), Nat.nth Nat.Prime i
    rw [prod_range_succ]
    exact lt_mul_of_one_lt_right (pos k) (pr k).one_lt
  have lm (k : ℕ) : log (P k : ℝ) = L k := (identities k).1
  have pp (k : ℕ) (hk : 2 ≤ k) : 1 < log (P k : ℝ) := by
    have h1p : P 1 = 2 := by simp [P,Nat.nth_prime_zero_eq_two]
    have hl : 2 < P k := h1p ▸ mono (show 1 < k from hk)
    have hp : (3 : ℝ) ≤ P k := by exact_mod_cast (show 3 ≤ P k from hl)
    exact (lt_log_iff_exp_lt (by linarith)).mpr (exp_one_lt_three.trans_le hp)
  have mp (k : ℕ) (hk : 2 ≤ k) : 0 < M (P k) := mul_pos (exp_pos _) (log_pos (pp k hk))
  have tp (k : ℕ) : 0 < ((P k).totient : ℝ) / P k :=
    div_pos (by exact_mod_cast Nat.totient_pos.mpr (pos k)) (by exact_mod_cast pos k)
  have lt (k : ℕ) : log (((P k).totient : ℝ) / P k) = -B k := (identities k).2
  have lM (k : ℕ) (hk : 2 ≤ k) :
      log (M (P k)) = eulerMascheroniConstant + log (log (L k)) := by
    dsimp [M]
    rw [log_mul (exp_pos _).ne' (log_pos (pp k hk)).ne', log_exp, lm]
  constructor
  · intro hr k hk
    let p : ℝ := Nat.nth Nat.Prime (k - 1)
    have hp : 0 < p := by dsimp [p]; exact_mod_cast (pr (k - 1)).pos
    have hlt : log (1 + 1 / p) < p⁻¹ := by
      have hs := log_lt_sub_one_of_pos (by positivity : 0 < 1 + 1 / p)
        (ne_of_gt (lt_add_of_pos_right _ (by positivity)))
      simpa only [add_sub_cancel_left, one_div] using hs
    have ht := tp k
    have hv := mp k hk
    change ((P k).totient : ℝ) / P k * (1 + 1 / p) * M (P k) < 1
    rw [← log_lt_log_iff (by positivity) zero_lt_one, log_one,
      log_mul (by positivity) hv.ne', log_mul ht.ne' (by positivity), lt, lM k hk]
    have hb : eulerMascheroniConstant + log (log (L k)) + p⁻¹ ≤ B k := h1 hr k hk
    linarith
  · intro h
    by_contra hr
    obtain ⟨k, hk, hb⟩ := h2 hr
    have hh : ((P k).totient : ℝ) / P k * M (P k) < 1 := h k hk
    rw [← log_lt_log_iff (mul_pos (tp k) (mp k hk)) zero_lt_one,
      log_one, log_mul (tp k).ne' (mp k hk).ne', lt, lM k hk] at hh
    exact (not_le_of_gt (show eulerMascheroniConstant + log (log (L k)) < B k by linarith)) hb

end OMA.R_mo_311650_R1_H1_R1
