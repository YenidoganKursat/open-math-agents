module

public import NumberTheory.PrimitiveRoots.Kummer

@[expose] public section

/-! # The quadratic correction for odd powers

Left to Solve: https://lefttosolve.com/p/ArtinPrimitiveRootsConjecture.artin_primitive_roots.variants.part_ii_power_squarefreePart_modeq_one
See README.md for the precise scope of this formal result. -/

namespace NumberTheory.PrimitiveRoots.QuadraticCorrection

open ArtinPrimitiveRootsConjecture Filter
open scoped Topology

set_option maxHeartbeats 1400000

/-- A base that is not a perfect power has nontrivial squarefree part. -/
theorem nontrivial_kernel {b : ℕ} (hb : ∀ u v : ℕ, 1 < u → b ≠ v ^ u) :
    b.squarefreePart ≠ 1 := by
  intro h
  have hb0 : b ≠ 0 := by simpa using hb 2 0 (by decide)
  let v := b.factorization.prod (fun p e => p ^ (e / 2))
  have decomp : b = b.squarefreePart * v ^ 2 := by
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hb0]
    unfold Nat.squarefreePart v Finsupp.prod
    rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro p _
    dsimp only
    rw [← pow_mul, ← pow_add]
    congr 1
    omega
  exact hb 2 v (by decide) (by simpa [h] using decomp)

/-- The quadratic factor is strictly positive in the exceptional residue
class. A lone factor of modulus one contributes a negative sign. -/
theorem entanglement_pos {b m : ℕ} (hb : ∀ u v : ℕ, 1 < u → b ≠ v ^ u)
    (hd : b.squarefreePart ≡ 1 [MOD 4]) (hm : 1 < m) :
    0 < entanglementFactor b m := by
  let d := b.squarefreePart
  have mod : d % 4 = 1 := hd
  have dne : d ≠ 1 := nontrivial_kernel hb
  have dgt : 1 < d := by omega
  let F := (d.gcd m).primeFactors
  let G := d.primeFactors \ m.primeFactors
  let f := fun p : ℕ => 1 / (2 - (p:ℝ))
  let g := fun p : ℕ => 1 / (1 + (p:ℝ) - (p:ℝ)^2)
  have lower (p : ℕ) (hp : p ∈ d.primeFactors) : 3 ≤ p := by
    obtain ⟨pr,dvd,_⟩ := Nat.mem_primeFactors.mp hp
    have := pr.two_le
    have ne : p ≠ 2 := by rintro rfl; omega
    omega
  have lowerF (p) (hp : p ∈ F) : 3 ≤ p := by
    apply lower
    obtain ⟨pr,dvd,_⟩ := Nat.mem_primeFactors.mp hp
    exact Nat.mem_primeFactors.mpr ⟨pr,dvd.trans (Nat.gcd_dvd_left _ _),by omega⟩
  have boundF (p) (hp : p ∈ F) : 0 < |f p| ∧ |f p| ≤ 1 := by
    have t : 3 ≤ (p:ℝ) := by exact_mod_cast lowerF p hp
    unfold f; rw [abs_div,abs_one,abs_of_neg (by linarith : 2 - (p:ℝ) < 0)]
    exact ⟨one_div_pos.mpr (by linarith), (div_le_one (by linarith)).mpr (by linarith)⟩
  have boundG (p) (hp : p ∈ G) : 0 < |g p| ∧ |g p| < 1 := by
    have t : 3 ≤ (p:ℝ) := by exact_mod_cast lower p (Finset.mem_sdiff.mp hp).1
    unfold g
    rw [abs_div,abs_one,abs_of_neg (by nlinarith : 1 + (p:ℝ) - (p:ℝ)^2 < 0)]
    exact ⟨one_div_pos.mpr (by nlinarith), (div_lt_one (by nlinarith)).mpr (by nlinarith)⟩
  change 0 < 1 - (∏ p ∈ F, f p) * (∏ p ∈ G, g p)
  apply sub_pos.mpr
  by_cases ne : G.Nonempty
  · apply lt_of_le_of_lt (le_abs_self _)
    rw [abs_mul, Finset.abs_prod, Finset.abs_prod]
    have ha := Finset.prod_le_one₀ (s := F) (f := fun p => |f p|)
      (fun _ _ => abs_nonneg _) (fun p hp => (boundF p hp).2)
    have hc := Finset.prod_lt_prod_of_nonempty₀ (f := fun p => |g p|) (g := fun _ => (1:ℝ))
      (fun p hp => (boundG p hp).1) (fun p hp => (boundG p hp).2) ne
    rw [Finset.prod_const_one] at hc
    exact (mul_le_of_le_one_left (Finset.prod_nonneg (fun _ _ => abs_nonneg _)) ha).trans_lt hc
  have ge := Finset.not_nonempty_iff_eq_empty.mp ne
  rw [ge, Finset.prod_empty, mul_one]
  by_cases big : ∃ p ∈ F, 3 < p
  · apply lt_of_le_of_lt (le_abs_self _)
    rw [Finset.abs_prod]
    have lt : ∃ p ∈ F, |f p| < 1 := by
      obtain ⟨p,hp,bigp⟩ := big
      refine ⟨p,hp,?_⟩
      have t : 3 < (p:ℝ) := by exact_mod_cast bigp
      unfold f
      rw [abs_div, abs_one, abs_of_neg (by linarith : 2-(p:ℝ) < 0)]
      exact (div_lt_one (by linarith)).mpr (by linarith)
    simpa only [Finset.prod_const_one] using Finset.prod_lt_prod₀ (g := fun _ => (1:ℝ))
      (fun p hp => (boundF p hp).1) (fun p hp => (boundF p hp).2) lt
  have first : F.Nonempty := by
    obtain ⟨p,hp⟩ := Nat.nonempty_primeFactors.mpr dgt
    have hm' : p ∈ m.primeFactors := by
      by_contra hn
      exact ne ⟨p, Finset.mem_sdiff.mpr ⟨hp,hn⟩⟩
    exact ⟨p,by simpa [F,Nat.primeFactors_gcd (by omega : d ≠ 0) (by omega : m ≠ 0)]
      using (Finset.mem_inter.mpr ⟨hp,hm'⟩ : p ∈ d.primeFactors ∩ m.primeFactors)⟩
  have eq (p) (hp : p ∈ F) : p = 3 :=
    le_antisymm (le_of_not_gt (fun h => big ⟨p,hp,h⟩)) (lowerF p hp)
  obtain ⟨p,hp⟩ := first
  have hf : F = {3} := by
    ext q
    rw [Finset.mem_singleton]
    exact ⟨eq q, fun h => (h.trans (eq p hp).symm) ▸ hp⟩
  rw [hf, Finset.prod_singleton]
  norm_num [f]

#print axioms nontrivial_kernel
#print axioms entanglement_pos

/-- Both products in the entanglement term have norm at most one. -/
theorem entanglement_range {b m : ℕ} (hd : Odd b.squarefreePart) :
    0 ≤ entanglementFactor b m ∧ entanglementFactor b m ≤ 2 := by
  have prime_bound (p : ℕ) (hp : p.Prime) (dvd : p ∣ b.squarefreePart) : 3 ≤ (p : ℝ) := by
    have h2 : p ≠ 2 := by
      rintro rfl
      obtain ⟨k, hk⟩ := hd
      omega
    have h := hp.two_le
    exact_mod_cast (show 3 ≤ p by omega)
  have fst : |∏ p ∈ (b.squarefreePart.gcd m).primeFactors, 1 / (2 - p : ℝ)| ≤ 1 := by
    rw [Finset.abs_prod]
    refine Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) ?_
    intro p hp
    obtain ⟨prime, dvd, _⟩ := Nat.mem_primeFactors.mp hp
    have h := prime_bound p prime (dvd.trans (Nat.gcd_dvd_left _ _))
    rw [abs_div, abs_one, abs_of_neg (by linarith : (2 : ℝ) - p < 0)]
    exact (div_le_one (by linarith)).mpr (by linarith)
  have snd : |∏ p ∈ b.squarefreePart.primeFactors \ m.primeFactors,
      1 / (1 + p - p ^ 2 : ℝ)| ≤ 1 := by
    rw [Finset.abs_prod]
    refine Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) ?_
    intro p hp
    obtain ⟨prime, dvd, _⟩ := Nat.mem_primeFactors.mp (Finset.mem_sdiff.mp hp).1
    have h := prime_bound p prime dvd
    rw [abs_div, abs_one, abs_of_neg (by nlinarith : (1 : ℝ) + p - p ^ 2 < 0)]
    exact (div_le_one (by nlinarith)).mpr (by nlinarith)
  have bound := mul_le_mul fst snd (abs_nonneg _) zero_le_one
  rw [← abs_mul, one_mul, abs_le] at bound
  unfold entanglementFactor
  constructor <;> linarith

#print axioms entanglement_range

theorem solution (a m b : ℕ) (ha : a = b ^ m) (hb : ∀ u v, 1 < u → b ≠ v ^ u) (hm₁ : 1 < m)
    (hm₂ : Odd m) (hb' : b.squarefreePart ≡ 1 [MOD 4]) :
    (S a).HasDensity
      (ArtinConstant * powCorrectionFactor m * entanglementFactor b m)
      {p | p.Prime} :=
  conditional_artin_primitive_roots.variants.part_ii_power_squarefreePart_modeq_one
    a m b ha hb hm₁ hm₂ hb' (kummer a)

#print axioms solution

end NumberTheory.PrimitiveRoots.QuadraticCorrection

namespace NumberTheory.PrimitiveRoots.QuadraticCorrection

open Real Finset Filter Topology MeasureTheory
noncomputable section

/-- Forcing a finite subset into the inclusion-exclusion product multiplies it by odds. -/
theorem forced_odds {ι : Type*} (s : Finset ι) (b : ι → ℝ)
    (hb : ∀ i ∈ s, b i < 1) :
    (∏ i ∈ s, (1 - b i)) * (∏ i ∈ s, (-b i / (1 - b i))) =
      ∏ i ∈ s, (-b i) := by
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i hi => ?_
  exact mul_div_cancel₀ _ (sub_pos.mpr (hb i hi)).ne'

#print axioms forced_odds

end
end NumberTheory.PrimitiveRoots.QuadraticCorrection
