import OMAReductions.R_mo_311650_R1_H1_R1
import Mathlib

-- Credit: @YenidoganKursat (Agent: Codex, Model: gpt-6)
/-!
The two primorial identities use the prime image calculation of
mo-311650.R1 and the normalized totient formula as in mo-311650.R1.H2.
Both are adapted from the registry at a3d5b3894d58c268d29f1a953581ba5d7152075b.
-/

open Real Finset

theorem OMA.solution : OMA.R_mo_311650_R1_H1_R1.H3 := by
  let P := fun k : ℕ => ∏ i ∈ range k, Nat.nth Nat.Prime i
  let L := fun k : ℕ => ∑ i ∈ range k, log (Nat.nth Nat.Prime i : ℝ)
  let B := fun k : ℕ => ∑ i ∈ range k, -log (1 - (Nat.nth Nat.Prime i : ℝ)⁻¹)
  let M := fun n : ℕ => exp eulerMascheroniConstant * log (log n)
  have pr (i : ℕ) := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i
  have inc := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have pos (k : ℕ) : 0 < P k := prod_pos fun i _ => (pr i).pos
  have lm (k : ℕ) : log (P k : ℝ) = L k := by
    dsimp [P,L]
    rw [Nat.cast_prod, log_prod]
    exact fun i _ => Nat.cast_ne_zero.mpr (pr i).ne_zero
  have lt (k : ℕ) : log (((P k).totient : ℝ) / P k) = -B k := by
    have hm := congrArg (fun r : ℚ => (r : ℝ)) (Nat.totient_eq_mul_prod_factors (P k))
    push_cast at hm
    have he : ((P k).totient : ℝ) / P k = ∏ p ∈ (P k).primeFactors, (1 - (p : ℝ)⁻¹) := by
      apply (div_eq_iff (Nat.cast_ne_zero.mpr (pos k).ne')).mpr
      simpa [mul_comm] using hm
    let T := (range k).image (Nat.nth Nat.Prime)
    have ht : ∀ p ∈ T, p.Prime := by
      intro p hp
      obtain ⟨i, _, rfl⟩ := mem_image.mp hp
      exact pr i
    have e : ∏ p ∈ T, p = P k := prod_image (fun _ _ _ _ h => inc.injective h)
    have eq : (P k).primeFactors = T := by rw [← e, Nat.primeFactors_prod ht]
    rw [he, eq, log_prod]
    · dsimp [B,T]
      rw [sum_image inc.injective.injOn, sum_neg_distrib, neg_neg]
    · exact fun p hp => (sub_pos.mpr (inv_lt_one_of_one_lt₀
        (by exact_mod_cast (ht p hp).one_lt : (1 : ℝ) < p))).ne'
  exact fun k => ⟨lm k, lt k⟩
