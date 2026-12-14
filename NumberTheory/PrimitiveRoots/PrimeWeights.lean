module

public import NumberTheory.PrimitiveRoots.SplittingLimit
import all FormalConjecturesProofs.Artin.KummerDegrees

/-! # Normalization over reduced residue classes

We recover the normalizer in A399926 by adding the finite sieve
densities over a complete reduced residue system.
-/

@[expose] public section
-- SPDX-License-Identifier: Apache-2.0
-- Copyright 2026 Guillaume Baud and the Left to Solve contributors.
-- Adapted from https://github.com/lefttosolve2/open-math-agents/tree/25819cc3c45f622f677773c564da0d9889a7be3a
-- Definitions by @Andolini001 from statements/oeis-a399926.lean.

open Filter Topology

namespace OMA.S_oeis_a399926

/-- The product R(n,m) from the OEIS comment. -/
def weight (n m : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors, (p - if m % p = 1 then 1 else 0)

/-- A306198, expressed as the sum of R over a complete reduced residue system. -/
def normalizer (n : ℕ) : ℕ :=
  ∑ m ∈ (Finset.Icc 1 n).filter (Nat.Coprime · n), weight n m

/-- The Kronecker symbol at 2. -/
def symbolAtTwo (c : ℤ) : ℤ :=
  if c % 2 = 0 then 0 else if c % 8 = 1 ∨ c % 8 = 7 then 1 else -1

/-- The Kronecker symbol for a positive denominator m. Split off its power
of 2 and use the Jacobi symbol for the odd part. -/
def kronecker (c : ℤ) (m : ℕ) : ℤ :=
  symbolAtTwo c ^ (m.factorization 2) *
    jacobiSym c (m / 2 ^ (m.factorization 2))

/-- The Artin constant, an Euler product over the primes. -/
noncomputable def artinConstant : ℝ :=
  ∏' p : {p : ℕ // p.Prime},
    (1 - (1 : ℝ) / ((p.val : ℝ) * ((p.val : ℝ) - 1)))

/-- Count the primes at most x in the progression for which g is a primitive root. -/
noncomputable def primeCount (g : ℤ) (n m x : ℕ) : ℕ :=
  {p : ℕ | p.Prime ∧ p ≤ x ∧ p ≡ m [MOD n] ∧
    IsPrimitiveRoot (g : ZMod p) (p - 1)}.ncard

end OMA.S_oeis_a399926

open OAI.NumberTheory.Transcendence.PeriodRelations.Frobenius
open ArtinLayerA OMA.S_oeis_a399926 Filter Topology
open scoped Classical
namespace NumberTheory.PrimitiveRoots.Progressions
noncomputable section

variable {a : ℤ} {n r X : ℕ}

def indices (X : ℕ) := (primorial X).primeFactors.erase 2

theorem indices_iff {q : ℕ} : q ∈ indices X ↔ q.Prime ∧ Odd q ∧ q ≤ X := by
  rw [indices,Finset.mem_erase, Nat.mem_primeFactors]
  constructor
  · rintro ⟨ne,h,d,_⟩
    exact ⟨h,h.odd_of_ne_two ne,h.dvd_primorial_iff.mp d⟩
  · rintro ⟨hp,ho,l⟩
    exact ⟨by rintro rfl; exact (by decide : ¬ Odd (2:ℕ)) ho,
      hp,hp.dvd_primorial_iff.mpr l,(primorial_pos X).ne'⟩

theorem only (X : ℕ) : OnlyOddPrimes (indices X) :=
  fun _ h => ⟨(indices_iff.mp h).1,(indices_iff.mp h).2.1⟩

def remaining (q : ℕ) : ℝ := 1 - 1 / ((q:ℝ)*((q:ℝ)-1))

def oddProduct (X : ℕ) := ∏ q ∈ indices X, remaining q

def multiplier (n X : ℕ) : ℝ :=
  (1 / (n.totient:ℝ)) * (∏ q ∈ indices X \ n.primeFactors, remaining q) *
    ∏ q ∈ n.primeFactors, if q = 2 then 1 else (1 / (q:ℝ))

theorem weight_formula (hn : 0 < n) (hr : r.Coprime n) (hX : n ≤ X) :
    proportion n r 1 * ∏ q ∈ indices X, (1 - loss n r q) =
      multiplier n X * (weight n r : ℝ) := by
  have base : Compatible n r 1 := ⟨r,Nat.ModEq.refl _,Nat.modEq_one⟩
  have he : proportion n r 1 = 1 / (n.totient:ℝ) := by simp [proportion,base]
  let f (q : ℕ) := if q = 2 then (1:ℝ) else 1 - loss n r q
  have e : (∏ q ∈ indices X, (1 - loss n r q)) =
      ∏ q ∈ indices X ∪ n.primeFactors, f q := by
    have e₁ : (∏ q ∈ indices X, (1 - loss n r q)) = ∏ q ∈ indices X, f q :=
      Finset.prod_congr rfl fun q h => (ite_eq_right (Finset.mem_erase.mp h).1).symm
    rw [e₁]
    apply Finset.prod_subset Finset.subset_union_left
    intro q h out
    obtain ⟨hq,d,_⟩ := Nat.mem_primeFactors.mp ((Finset.mem_union.mp h).resolve_left out)
    have eq : q = 2 := by
      by_contra ne
      exact out (indices_iff.mpr ⟨hq,hq.odd_of_ne_two ne,(Nat.le_of_dvd hn d).trans hX⟩)
    simp [f,eq]
  have outside : (∏ q ∈ (indices X ∪ n.primeFactors) \ n.primeFactors, f q) =
      ∏ q ∈ indices X \ n.primeFactors, remaining q := by
    rw [Finset.union_sdiff_right]
    refine Finset.prod_congr rfl fun q h => ?_
    obtain ⟨inside,out⟩ := Finset.mem_sdiff.mp h
    have no : ¬ q ∣ n := fun d =>
      out (Nat.mem_primeFactors.mpr ⟨(indices_iff.mp inside).1,d,hn.ne'⟩)
    simp [f,loss,remaining,no,(Finset.mem_erase.mp inside).1]
  have inside : (∏ q ∈ n.primeFactors, f q) =
      (∏ q ∈ n.primeFactors, if q = 2 then 1 else (1 / (q:ℝ))) * (weight n r : ℝ) := by
    rw [weight,Nat.cast_prod,← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun q h => ?_
    obtain ⟨hp,d,_⟩ := Nat.mem_primeFactors.mp h
    by_cases eq : q = 2
    · subst q
      have ne : ¬2 ∣ r := fun t => Nat.prime_two.not_dvd_one
        (hr.gcd_eq_one ▸ Nat.dvd_gcd t d)
      have hr2 : r % 2 = 1 := by omega
      norm_num [hr2,f]
    have nz : (q:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    by_cases one : r % q = 1
    · simp [f,eq,one,loss,d,Nat.cast_sub hp.one_le]
      field_simp
    · simp [f,eq,one,loss,d,nz]
  rw [he,e,← Finset.prod_sdiff (show n.primeFactors ⊆ indices X ∪ n.primeFactors from
    Finset.subset_union_right), outside,inside,multiplier]
  ring

def reduced (n : ℕ) := (Finset.Icc 1 n).filter (Nat.Coprime · n)

theorem normalizer_pos (hn : 0 < n) : 0 < normalizer n := by
  apply Finset.sum_pos' (fun _ _ => Nat.zero_le _)
  refine ⟨1,Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl,hn⟩,Nat.coprime_one_left _⟩,?_⟩
  unfold weight
  refine Finset.prod_pos fun q h => ?_
  have hq := (Nat.mem_primeFactors.mp h).1.two_le
  split <;> omega

theorem unique_rep {s : ℕ} (hr : r ∈ reduced n) (hs : s ∈ reduced n) (h : r ≡ s [MOD n]) :
    r = s := by
  have a := Finset.mem_Icc.mp (Finset.mem_filter.mp hr).1
  have b := Finset.mem_Icc.mp (Finset.mem_filter.mp hs).1
  rcases le_total r s with hle|hle
  · have d := (Nat.modEq_iff_dvd' hle).mp h
    by_contra ne
    have := Nat.le_of_dvd (by omega) d
    omega
  have d := (Nat.modEq_iff_dvd' hle).mp h.symm
  by_contra ne
  have := Nat.le_of_dvd (by omega) d
  omega

theorem representative (hn : 0 < n) {p : ℕ} (hp : p.Prime) (big : n < p) :
    ∃ r ∈ reduced n, p ≡ r [MOD n] := by
  let t := (p-1)%n + 1
  have ht : p ≡ t [MOD n] := by
    conv => lhs; rw [← Nat.sub_add_cancel hp.one_le]
    exact (Nat.mod_modEq (p-1) n).symm.add_right 1
  have ct : t.Coprime n := ht.symm.gcd_eq.trans
    (hp.coprime_iff_not_dvd.mpr (fun d => not_le.mpr big (Nat.le_of_dvd hn d))).gcd_eq_one
  exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.succ_pos _,Nat.mod_lt _ hn⟩,ct⟩,ht⟩
private theorem sum_classes (ha : PowerFree a) (hn : 0 < n) (hX : n ≤ X) (T : Finset ℕ)
    (sub : T ⊆ reduced n) :
    PrimeDensity {p | ∃ r ∈ T, p ∈ kept a n r 1 (indices X)}
      (multiplier n X * ∑ r ∈ T, (weight n r : ℝ)) := by
  induction T using Finset.induction_on with
  | empty => simpa using (primeScale.hasDensity_finite Set.finite_empty)
  | @insert r U out ih =>
    have hr := sub (Finset.mem_insert_self r U)
    have hs : U ⊆ reduced n := (Finset.subset_insert _ _).trans sub
    have hr' := (Finset.mem_filter.mp hr).2
    have d := kept_density ha hn hr' _ (only X) odd_one squarefree_one
      (fun _ _ => Nat.coprime_one_right _)
    rw [weight_formula hn hr' hX] at d
    have hd : Disjoint (kept a n r 1 (indices X)) {p | ∃ s ∈ U, p ∈ kept a n s 1 (indices X)} := by
      rw [Set.disjoint_left]
      rintro p hp ⟨s,hs',h⟩
      have eq := unique_rep hr (hs hs') (hp.1.symm.trans h.1)
      exact out (eq.symm ▸ hs')
    have he : {p | ∃ s ∈ insert r U, p ∈ kept a n s 1 (indices X)} =
        kept a n r 1 (indices X) ∪ {p | ∃ s ∈ U, p ∈ kept a n s 1 (indices X)} := by
      ext p
      simp
    rw [he,Finset.sum_insert out,mul_add]
    exact d.union (ih hs) hd

theorem multiplier_eq (ha : PowerFree a) (hn : 0 < n) (hX : n ≤ X) :
    multiplier n X * (normalizer n : ℝ) = oddProduct X := by
  have hsum := sum_classes ha hn hX (reduced n) (Finset.Subset.refl _)
  have eq : (normalizer n:ℝ) = ∑ r ∈ reduced n, (weight n r:ℝ) := by
    rw [normalizer,reduced,Nat.cast_sum]
  rw [eq]
  have htotal := kept_density ha (show 0 < 1 by decide) (Nat.coprime_one_right 0)
    _ (only X) odd_one squarefree_one (fun _ _ => Nat.coprime_one_right _)
  have loss' (q : ℕ) (hq : q ∈ indices X) : 1 - loss 1 0 q = remaining q := by
    simp [remaining,loss,(indices_iff.mp hq).1.not_dvd_one]
  have u : proportion 1 0 1 = 1 := by
    have co : Compatible 1 0 1 := ⟨1,Nat.modEq_one,Nat.modEq_one⟩
    simp [proportion,co]
  rw [u,one_mul,Finset.prod_congr rfl loss'] at htotal
  apply HasDensity.unique _ htotal
  apply hsum.congr
  have ev : ∀ᶠ p : Nat.Primes in fullPrimes, n < p.val := by
    apply primeScale.full_le_cofinite
    exact (primeScale.finite n).subset fun p h => (show p.val ≤ n from Nat.le_of_not_lt h)
  filter_upwards [ev] with p large
  obtain ⟨r,h,e⟩ := representative hn p.property large
  exact ⟨fun ⟨_,_,hp⟩ => ⟨Nat.modEq_one,hp.2⟩,fun hp => ⟨r,h,e,hp.2⟩⟩

theorem finite_density (ha : PowerFree a) (hn : 0 < n) (hr : r.Coprime n) (hX : n ≤ X) :
    PrimeDensity (kept a n r 1 (indices X))
      ((weight n r:ℝ) / normalizer n * oddProduct X) := by
  have d := kept_density ha hn hr _ (only X) odd_one squarefree_one
      (fun _ _ => Nat.coprime_one_right _)
  rw [weight_formula hn hr hX] at d
  rw [← multiplier_eq ha hn hX]
  have nz : (normalizer n:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (normalizer_pos hn).ne'
  rwa [show (weight n r:ℝ) / normalizer n * (multiplier n X * normalizer n) =
    multiplier n X * weight n r by field_simp]

def primesUpTo (X : ℕ) := primeScale.finite X |>.toFinset

theorem finite_products :
    Tendsto oddProduct atTop (𝓝 (2 * artinConstant)) := by
  have cofinal : Tendsto primesUpTo atTop atTop := by
    rw [tendsto_atTop]
    intro S
    filter_upwards [eventually_ge_atTop (S.sup fun q => q.val)] with X hx
    intro q hq
    rw [primesUpTo,Set.Finite.mem_toFinset]
    exact (show q.val ≤ X from (Finset.le_sup (f := fun q : Nat.Primes => q.val) hq).trans hx)
  have ht : Tendsto (fun X => ∏ q ∈ primesUpTo X, remaining q.val) atTop (𝓝 artinConstant) :=
    hasProd_artinConstant.comp cofinal
  have h := ht.const_mul 2
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with X hx
  have eq : (primesUpTo X).image (fun p : Nat.Primes => p.val) = (primorial X).primeFactors := by
    ext q
    rw [Finset.mem_image,Nat.mem_primeFactors]
    constructor
    · rintro ⟨p,hp,rfl⟩
      rw [primesUpTo,Set.Finite.mem_toFinset] at hp
      exact ⟨p.property,p.property.dvd_primorial_iff.mpr hp,(primorial_pos X).ne'⟩
    · rintro ⟨hq,d,_⟩
      exact ⟨(⟨q,hq⟩ : Nat.Primes), (Set.Finite.mem_toFinset _).mpr (hq.dvd_primorial_iff.mp d),rfl⟩
  have mem : 2 ∈ (primorial X).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two,Nat.prime_two.dvd_primorial_iff.mpr hx,(primorial_pos X).ne'⟩
  have he : (∏ q ∈ (primorial X).primeFactors, remaining q) =
      ∏ q ∈ primesUpTo X, remaining q.val := by
    rw [← eq]
    exact Finset.prod_image (s := primesUpTo X) (g := fun p : Nat.Primes => p.val)
      (f := remaining) (fun _ _ _ _ h => Subtype.ext h)
  change 2 * (∏ q ∈ primesUpTo X, remaining q.val) = oddProduct X
  rw [← he, ← Finset.mul_prod_erase _ remaining mem,← mul_assoc,show 2 * remaining 2 = 1 by
    norm_num [remaining],one_mul]
  rfl

#print axioms finite_density
#print axioms finite_products

end
end NumberTheory.PrimitiveRoots.Progressions
