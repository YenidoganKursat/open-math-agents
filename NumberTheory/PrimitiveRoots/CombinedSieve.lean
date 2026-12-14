module
public import NumberTheory.PrimitiveRoots.ProgressionSieve

/-! # Primitive roots in a fixed progression

In a class with negative symbol the test at two is automatic. At any
finite level the excess count over the primitive roots of this class
is at most the global excess. Taking two successive limits removes it.
-/

@[expose] public section
open OAI.NumberTheory.Transcendence.PeriodRelations.Frobenius
open ArtinLayerA OMA.S_oeis_a399926 Filter Topology
open scoped Classical

namespace NumberTheory.PrimitiveRoots.Progressions
noncomputable section
variable {a c : ℤ} {b p n r X : ℕ}

def survives (a : ℤ) (n r X p : ℕ) : Prop :=
  p ≡ r [MOD n] ∧ splitsInKummer a 1 p ∧
    ∀ q ∈ indices X, ¬ splitsInKummer a q p

def inSieve (a : ℤ) (X p : ℕ) : Prop :=
  p.Prime ∧ ¬ (p : ℤ) ∣ a ∧
    ∀ q ∈ (primorial X).primeFactors, ¬splitsInKummer a q p

private theorem test_two (e : a = (b:ℤ)^2*c)
    (h : Odd p → jacobiSym c p = -1) : ¬splitsInKummer a 2 p := by
  rintro ⟨hp,hn,hd,hu⟩
  have he : p ≠ 2 := by rintro rfl; norm_num at hd
  have ho := hp.odd_of_ne_two he
  have : Fact p.Prime := ⟨hp⟩
  have ha := mt (ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp hn
  rw [e, Int.cast_mul, Int.cast_pow] at hu ha
  have hb := left_ne_zero_of_mul ha
  have hc := right_ne_zero_of_mul ha
  have h2 : (p-1)/2 = p/2 := by obtain ⟨j,hj⟩ := ho; omega
  rw [h2, mul_pow, (ZMod.euler_criterion p hb).mp (IsSquare.sq _),one_mul] at hu
  exact ZMod.nonsquare_of_jacobiSym_eq_neg_one (h ho) ((ZMod.euler_criterion p hc).mpr hu)

private theorem root_sieves (h : p ∈ S a) (X : ℕ) : inSieve a X p := by
  obtain ⟨hp,ho⟩ := h
  have : Fact p.Prime := ⟨hp⟩
  have hn : ¬(p : ℤ) ∣ a := by
    intro d
    rw [(ZMod.intCast_zmod_eq_zero_iff_dvd a p).mpr d,orderOf_zero] at ho
    have := hp.two_le
    omega
  exact ⟨hp,hn,fun q hq => (mem_S_iff_forall_prime_not_splitsInKummer hp hn).mp
    ⟨hp,ho⟩ q (Nat.prime_of_mem_primeFactors hq)⟩

private theorem local_sieves (e : a = (b:ℤ)^2*c)
    (h : ∀ p, Odd p → p ≡ r [MOD n] → jacobiSym c p = -1)
    (v : survives a n r X p) : inSieve a X p := by
  obtain ⟨hr,h₁,hq⟩ := v
  obtain ⟨hp,hn⟩ := splitsInKummer_one.mp h₁
  refine ⟨hp,hn,fun q hd => ?_⟩
  by_cases eq : q = 2
  · subst q
    exact test_two e (fun ho => h p ho hr)
  · exact hq q (Finset.mem_erase.mpr ⟨eq,hd⟩)

private theorem root_survives (hr : p ≡ r [MOD n]) (hp : p ∈ S a) (X : ℕ) :
    survives a n r X p := by
  obtain ⟨h₁,h₂,h₃⟩ := root_sieves hp X
  exact ⟨hr,splitsInKummer_one.mpr ⟨h₁,h₂⟩,fun q hq => h₃ q (Finset.mem_erase.mp hq).2⟩

def localCount (a : ℤ) (n r X x : ℕ) :=
  ((Finset.range (x+1)).filter (survives a n r X)).card

private theorem total_eq (x : ℕ) : primeCountLt (x+1) = Nat.primeCounting x := by
  rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
  rfl

private theorem count_total (x : ℕ) :
    {p : Nat.Primes | p.val ≤ x}.ncard = Nat.primeCounting x := by
  erw [← Set.ncard_image_of_injective _ Nat.Primes.coe_nat_injective, ← total_eq]
  have he : Subtype.val '' {p : Nat.Primes | p.val ≤ x} =
      (↑((Finset.range (x+1)).filter Nat.Prime) : Set ℕ) := by
    ext p
    simp only [Set.mem_image, Finset.mem_coe, Finset.mem_filter,
      Finset.mem_range, Nat.lt_succ_iff]
    exact ⟨by rintro ⟨q,h,rfl⟩; exact ⟨h,q.property⟩, fun h => ⟨⟨p,h.2⟩,h.1,rfl⟩⟩
  erw [he, Set.ncard_coe_finset]
  rfl

private theorem count_local (x : ℕ) :
    {p : Nat.Primes | p.val ≤ x ∧ p ∈ kept a n r 1 (indices X)}.ncard =
      localCount a n r X x := by
  erw [← Set.ncard_image_of_injective _ Nat.Primes.coe_nat_injective]
  have he : Subtype.val '' {p : Nat.Primes | p.val ≤ x ∧ p ∈ kept a n r 1 (indices X)} =
      (↑((Finset.range (x+1)).filter (survives a n r X)) : Set ℕ) := by
    ext p
    simp only [Set.mem_image, Finset.mem_coe, Finset.mem_filter,
      Finset.mem_range, Nat.lt_succ_iff]
    exact ⟨by rintro ⟨q,h,rfl⟩; exact h, fun h => ⟨⟨p,h.2.2.1.1⟩,h,rfl⟩⟩
  erw [he, Set.ncard_coe_finset]
  rfl

private theorem count_target (x : ℕ) : primeCount a n r x =
    ((Finset.range (x+1)).filter fun p => p ≡ r [MOD n] ∧ p ∈ S a).card := by
  let t := (Finset.range (x+1)).filter fun p => p ≡ r [MOD n] ∧ p ∈ S a
  have he : (↑t : Set ℕ) = {p : ℕ | p.Prime ∧ p ≤ x ∧ p ≡ r [MOD n] ∧
      IsPrimitiveRoot (a : ZMod p) (p - 1)} := by
    ext p
    simp only [t, Finset.mem_coe, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff,
      Set.mem_ofPred_eq, S, IsPrimitiveRoot.iff_orderOf]
    tauto
  rw [primeCount, ← he, Set.ncard_coe_finset]

def localDensity (n r X : ℕ) := (weight n r : ℝ) / normalizer n * oddProduct X

theorem local_limit (ha : PowerFree a) (hn : 0 < n) (hr : r.Coprime n) (hX : n ≤ X) :
    Tendsto (fun x => (localCount a n r X x : ℝ) / Nat.primeCounting x)
      atTop (𝓝 (localDensity n r X)) := by
  simpa only [count_total,count_local,localDensity] using
    primeDensity_iff.mp (finite_density ha hn hr hX)

theorem count_bounds (e : a = (b:ℤ)^2*c)
    (h : ∀ p, Odd p → p ≡ r [MOD n] → jacobiSym c p = -1) (X x : ℕ) :
    primeCount a n r x ≤ localCount a n r X x ∧
    localCount a n r X x + primRootCount a (x+1) ≤
      primeCount a n r x + siftedCount a (primorial X) (x+1) := by
  let A := (Finset.range (x+1)).filter (survives a n r X)
  let B := (Finset.range (x+1)).filter fun p => p ∈ S a
  let T := (Finset.range (x+1)).filter fun p => p ≡ r [MOD n] ∧ p ∈ S a
  let U := (Finset.range (x+1)).filter (inSieve a X)
  have eq : siftedCount a (primorial X) (x+1) = U.card := by
    unfold siftedCount
    congr 1
    ext p
    simp only [Finset.mem_filter,U,inSieve]
  rw [count_target,eq]
  change T.card ≤ A.card ∧ A.card + B.card ≤ T.card + U.card
  constructor
  · apply Finset.card_le_card
    intro p hp
    obtain ⟨hp,hr,hs⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨hp,root_survives hr hs X⟩
  rw [← Finset.card_union_add_card_inter, add_comm T.card]
  apply Nat.add_le_add <;> apply Finset.card_le_card
  · intro p hp
    apply Finset.mem_filter.mpr
    rcases Finset.mem_union.mp hp with ha | hb
    · obtain ⟨hx,hs⟩ := Finset.mem_filter.mp ha
      exact ⟨hx,local_sieves e h hs⟩
    · obtain ⟨hx,hs⟩ := Finset.mem_filter.mp hb
      exact ⟨hx,root_sieves hs X⟩
  · intro p hp
    obtain ⟨ha,hb⟩ := Finset.mem_inter.mp hp
    obtain ⟨hx,hs⟩ := Finset.mem_filter.mp hb
    exact Finset.mem_filter.mpr ⟨hx,(Finset.mem_filter.mp ha).2.1,hs⟩

theorem negative_limit (ha : PowerFree a) (hne : a ≠ -1) (hn : 0 < n) (hr : r.Coprime n)
    (e : a = (b:ℤ)^2*c) (h : ∀ p, Odd p → p ≡ r [MOD n] → jacobiSym c p = -1)
    (erh : ∀ k, Squarefree k → ERH.ExtendedRiemannHypothesis (KummerField a k)) :
    Tendsto (fun x => (primeCount a n r x : ℝ) / Nat.primeCounting x)
      atTop (𝓝 ((2 * (weight n r : ℝ) / normalizer n) * artinConstant)) := by
  have lim : Tendsto (localDensity n r) atTop
      (𝓝 ((2 * (weight n r : ℝ) / normalizer n) * artinConstant)) := by
    rw [show (2 * (weight n r : ℝ) / normalizer n) * artinConstant =
      (weight n r : ℝ) / normalizer n * (2 * artinConstant) by ring]
    exact finite_products.const_mul _
  have lower := lim.sub ((cutoff_limit ha hne).sub_const (hooleyDensity a))
  rw [sub_self,sub_zero] at lower
  refine tendsto_order.2 ⟨fun l hl => ?_, fun u hu => ?_⟩
  · obtain ⟨X,hX,hXn⟩ :=
      ((lower.eventually (lt_mem_nhds hl)).and (eventually_ge_atTop n)).exists
    have upper := (fixed_sieve ha erh X).comp (tendsto_add_atTop_nat 1)
    have roots := (unrestricted ha hne erh).comp (tendsto_add_atTop_nat 1)
    simp only [Function.comp_def,total_eq] at upper roots
    have comb := (local_limit ha hn hr hXn).sub (upper.sub roots)
    filter_upwards [comb.eventually (lt_mem_nhds hX)] with x hx
    refine hx.trans_le ?_
    have card := (count_bounds e h X x).2
    have le : (localCount a n r X x : ℝ) + primRootCount a (x+1) ≤
        (primeCount a n r x : ℝ) + siftedCount a (primorial X) (x+1) := by exact_mod_cast card
    rw [← sub_div,← sub_div]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  · obtain ⟨X,hX,hXn⟩ :=
      ((lim.eventually (gt_mem_nhds hu)).and (eventually_ge_atTop n)).exists
    filter_upwards [(local_limit ha hn hr hXn).eventually (gt_mem_nhds hX)] with x hx
    exact lt_of_le_of_lt (div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (count_bounds e h X x).1) (by positivity)) hx

#print axioms count_bounds
#print axioms negative_limit

end
end NumberTheory.PrimitiveRoots.Progressions
