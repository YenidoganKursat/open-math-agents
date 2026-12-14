module

public import NumberTheory.PrimitiveRoots.RationalDensity
public import NumberTheory.PrimitiveRoots.Density

@[expose] public section

/-! # The primitive-root count for an odd numerator divided by two -/

open ArtinLayerA Filter Topology
open scoped Classical

namespace NumberTheory.PrimitiveRoots.Radicals

/-- The two possible exceptions, the prime two and primes dividing the
numerator, cannot contribute to the order condition. -/
theorem membership (a : ℤ) (p : ℕ) :
    p ∈ avoids a ↔ p.Prime ∧ p ≠ 2 ∧ orderOf ((a : ZMod p) * (2 : ZMod p)⁻¹) = p-1 := by
  by_cases hp : p.Prime
  swap
  · simp [avoids, hp]
  let : Fact p.Prime := ⟨hp⟩
  by_cases bad : (p:ℤ) ∣ 2 * a
  · have lhs : p ∉ avoids a := fun h => h.2.1 bad
    rw [iff_false_intro lhs, false_iff]
    rintro ⟨_,hne,hord⟩
    rcases (Nat.prime_iff_prime_int.mp hp).dvd_mul.mp bad with h|h
    · have hd : p ∣ 2 := Int.ofNat_dvd_left.mp h
      exact hne (le_antisymm (Nat.le_of_dvd (by decide) hd) hp.two_le)
    · have zero : (a : ZMod p) = 0 := Classical.byContradiction fun hn => intCast_zmod_ne_zero_iff.mp hn h
      rw [zero, zero_mul, orderOf_zero] at hord
      have := hp.two_le
      omega
  have ne2 : p ≠ 2 := by rintro rfl; exact bad (dvd_mul_right _ _)
  have ha : (a:ZMod p) ≠ 0 := intCast_zmod_ne_zero_iff.mpr
    (fun h => bad (dvd_mul_of_dvd_right h _))
  have ht : (2:ZMod p) ≠ 0 := by
    have h : ((2:ℤ):ZMod p) ≠ 0 := intCast_zmod_ne_zero_iff.mpr
      (fun h => bad (dvd_mul_of_dvd_left h _))
    simpa using h
  let y := (a:ZMod p) * (2 : ZMod p)⁻¹
  let b := (y.val : ℤ)
  have eb : (b:ZMod p) = y := by simp [b]
  have nb : ¬(p:ℤ) ∣ b := intCast_zmod_ne_zero_iff.mp
    (by rw [eb]; exact mul_ne_zero ha (inv_ne_zero ht))
  have hs (q : ℕ) : splitsInKummer b q p ↔ splits a q p := by
    simp only [splitsInKummer, splits, hp, nb, bad, not_false_eq_true, true_and, eb, y]
    exact and_congr_right fun _ => by rw [← div_eq_mul_inv, div_pow, div_eq_one_iff_eq (pow_ne_zero _ ht)]
  rw [avoid_iff hp bad]
  simp_rw [← hs]
  rw [← mem_S_iff_forall_prime_not_splitsInKummer hp nb]
  simp only [ArtinLayerA.S, Set.mem_ofPred_eq, hp, ne2, ne_eq, not_false_eq_true,
    true_and, eb, y]

theorem cutoff (a : ℤ) (N : ℕ) :
    primitive a (N+1) =
      Set.ncard {p : ℕ | p ≤ N ∧ p.Prime ∧ p ≠ 2 ∧
        orderOf ((a : ZMod p) * (2 : ZMod p)⁻¹) = p - 1} := by
  let F := (Finset.range (N+1)).filter fun p => p ∈ avoids a
  have he : (↑F : Set ℕ) = {p : ℕ | p ≤ N ∧ p.Prime ∧ p ≠ 2 ∧
      orderOf ((a : ZMod p) * (2 : ZMod p)⁻¹) = p - 1} := by
    ext p
    simp only [F, Finset.mem_coe, Finset.mem_filter, Finset.mem_range, Set.mem_ofPred_eq,
      Nat.lt_succ_iff, membership]
  rw [← he, Set.ncard_coe_finset]
  rfl

theorem half_of_erh {a : ℤ} (h : Eligible a)
    (erh : ∀ b : ℤ, ∀ j : ℕ, Squarefree j → ERH.ExtendedRiemannHypothesis (KummerField b j)) :
    ArtinPrimitiveRootsConjecture.HalfDensity a := by
  have hd := (density h erh).comp (tendsto_add_atTop_nat 1)
  change Tendsto (fun N : ℕ => (primitive a (N+1) : ℝ) / (primeCountLt (N+1) : ℝ))
    atTop (𝓝 ArtinLayerA.ArtinConstant) at hd
  have pc (N : ℕ) : primeCountLt (N+1) = Nat.primeCounting N := by
    rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
    rfl
  simp_rw [cutoff, pc] at hd
  exact hd

#print axioms membership
#print axioms half_of_erh

end NumberTheory.PrimitiveRoots.Radicals
