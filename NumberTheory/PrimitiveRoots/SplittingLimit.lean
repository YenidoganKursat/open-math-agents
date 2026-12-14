module
public import NumberTheory.PrimitiveRoots.CyclotomicSplitting

/-! # A finite sieve in a reduced residue class

The residue and splitting conditions at level k combine by the Chinese
remainder theorem. Adding a new prime index either changes the modulus
or tests a residue that has already been fixed.
-/

@[expose] public section
open OAI.NumberTheory.Transcendence.PeriodRelations.Frobenius
open Filter Topology ArtinLayerA
open scoped Classical

namespace NumberTheory.PrimitiveRoots.Progressions
noncomputable section

variable {a : ℤ} {k n r q : ℕ}

def Compatible (n r k : ℕ) : Prop := ∃ t, t ≡ r [MOD n] ∧ t ≡ 1 [MOD k]

def proportion (n r k : ℕ) : ℝ :=
  if Compatible n r k then 1 / ((k:ℝ) * (n.lcm k).totient) else 0

theorem one_level (ha : PowerFree a) (hn : 0 < n) (hr : r.Coprime n) (hk : Odd k) :
    PrimeDensity {p : Nat.Primes | p.val ≡ r [MOD n] ∧ splitsInKummer a k p.val}
      (proportion n r k) := by
  have aux (p : Nat.Primes) (h : splitsInKummer a k p.val) : p.val ≡ 1 [MOD k] :=
    ((Nat.modEq_iff_dvd' p.property.one_le).mpr h.2.2.1).symm
  unfold proportion
  split_ifs with h
  · obtain ⟨t,ht,h1⟩ := h
    have tn : t.Coprime n := ht.gcd_eq.trans hr.gcd_eq_one
    have tk : t.Coprime k := h1.gcd_eq.trans (Nat.gcd_one_left _)
    have co : t.Coprime (n.lcm k) := (tn.mul_right tk).of_dvd_right
      (Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _))
    have kp : 0 < k := Nat.pos_of_ne_zero (by rintro rfl; exact (by decide : ¬Odd (0:ℕ)) hk)
    let : NeZero k := ⟨kp.ne'⟩
    let : NeZero (n.lcm k) := ⟨(Nat.lcm_pos hn kp).ne'⟩
    refine (prime_class ha hk (Nat.dvd_lcm_right n k) co h1).congr (Eventually.of_forall ?_)
    intro p
    exact and_congr_left fun hp =>
      ⟨fun e => (e.of_dvd (Nat.dvd_lcm_left n k)).trans ht,
       fun e => Nat.modEq_and_modEq_iff_modEq_lcm.mp ⟨e.trans ht.symm,(aux p hp).trans h1.symm⟩⟩
  · have e : {p : Nat.Primes | p.val ≡ r [MOD n] ∧ splitsInKummer a k p.val} = ∅ :=
      Set.eq_empty_of_forall_notMem fun p hp => h ⟨p.val,hp.1,aux p hp.2⟩
    rw [e]
    exact primeScale.hasDensity_finite Set.finite_empty

def loss (n r q : ℕ) : ℝ :=
  if q ∣ n then if r % q = 1 then 1 / (q:ℝ) else 0
  else 1 / ((q:ℝ) * ((q:ℝ)-1))

theorem proportion_mul (hq : q.Prime) (h : q.Coprime k) (n r : ℕ) :
    proportion n r (k*q) = proportion n r k * loss n r q := by
  have prev : Compatible n r (k*q) → Compatible n r k := by
    rintro ⟨t,h₁,h₂⟩
    exact ⟨t,h₁,h₂.of_dvd (dvd_mul_right _ _)⟩
  by_cases H : Compatible n r k
  swap
  · simp [proportion,H,mt prev H]
  obtain ⟨t,ht,h1⟩ := H
  have base : Compatible n r k := ⟨t,ht,h1⟩
  by_cases d : q ∣ n
  · have ll : n.lcm (k*q) = n.lcm k := by
      refine Nat.dvd_antisymm (Nat.lcm_dvd (Nat.dvd_lcm_left _ _) ?_)
        (Nat.lcm_dvd (Nat.dvd_lcm_left _ _) ((dvd_mul_right k q).trans (Nat.dvd_lcm_right _ _)))
      exact h.symm.mul_dvd_of_dvd_of_dvd (Nat.dvd_lcm_right _ _) (d.trans (Nat.dvd_lcm_left _ _))
    have en : Compatible n r (k*q) ↔ r % q = 1 := by
      have e : r % q = 1 ↔ r ≡ 1 [MOD q] := by
        change r % q = 1 ↔ r % q = 1 % q
        rw [Nat.mod_eq_of_lt hq.one_lt]
      rw [e]
      constructor
      · rintro ⟨s,hs,hs'⟩
        exact (hs.symm.of_dvd d).trans (hs'.of_dvd (dvd_mul_left _ _))
      · exact fun hy => ⟨t,ht,(Nat.modEq_and_modEq_iff_modEq_mul h.symm).mp
          ⟨h1,(ht.of_dvd d).trans hy⟩⟩
    by_cases he : r % q = 1
    · simp [proportion,loss,base,d,he,en,ll,div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc]
    · simp [proportion,loss,base,d,he,en]
  have co : q.Coprime (n.lcm k) :=
    ((hq.coprime_iff_not_dvd.mpr d).mul_right h).of_dvd_right
      (Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _))
  have ll : n.lcm (k*q) = n.lcm k * q := by
    apply Nat.dvd_antisymm
    · exact Nat.lcm_dvd ((Nat.dvd_lcm_left n k).trans (dvd_mul_right _ _))
        (Nat.mul_dvd_mul (Nat.dvd_lcm_right _ _) (dvd_refl q))
    exact co.symm.mul_dvd_of_dvd_of_dvd (Nat.lcm_dvd (Nat.dvd_lcm_left _ _)
      ((dvd_mul_right k q).trans (Nat.dvd_lcm_right _ _)))
      ((dvd_mul_left q k).trans (Nat.dvd_lcm_right _ _))
  have ok : Compatible n r (k*q) := by
    obtain ⟨u,hu,he⟩ := Nat.chineseRemainder co.symm t 1
    exact ⟨u,(hu.of_dvd (Nat.dvd_lcm_left _ _)).trans ht,
      (Nat.modEq_and_modEq_iff_modEq_mul h.symm).mp
        ⟨(hu.of_dvd (Nat.dvd_lcm_right _ _)).trans h1,he⟩⟩
  simp only [proportion,loss,base,ok,d,ite_true,ite_false,ll,Nat.totient_mul co.symm,
    Nat.totient_prime hq,Nat.cast_mul,Nat.cast_sub hq.one_le,Nat.cast_one]
  simp [div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc]

def kept (a : ℤ) (n r k : ℕ) (F : Finset ℕ) : Set Nat.Primes :=
  {p | p.val ≡ r [MOD n] ∧ splitsInKummer a k p.val ∧ ∀ q ∈ F, ¬splitsInKummer a q p.val}

def OnlyOddPrimes (F : Finset ℕ) : Prop := ∀ q ∈ F, q.Prime ∧ Odd q

theorem kept_density (ha : PowerFree a) (hn : 0 < n) (hr : r.Coprime n) (F : Finset ℕ)
    (hF : OnlyOddPrimes F) (hk : Odd k) (hs : Squarefree k) (hc : ∀ q ∈ F, q.Coprime k) :
    PrimeDensity (kept a n r k F) (proportion n r k * ∏ q ∈ F, (1 - loss n r q)) := by
  induction F using Finset.induction_on generalizing k with
  | empty => simpa [kept] using one_level ha hn hr hk
  | @insert q F out ih =>
    have prime := (hF q (Finset.mem_insert_self _ _)).1
    have odd := (hF q (Finset.mem_insert_self _ _)).2
    have sub : F ⊆ insert q F := Finset.subset_insert _ _
    have cf : ∀ p ∈ F, p.Coprime k := fun p h => hc p (sub h)
    have cq := hc q (Finset.mem_insert_self _ _)
    have hF' : OnlyOddPrimes F := fun p h => hF p (sub h)
    have sq : Squarefree (k*q) := Nat.squarefree_mul_iff.mpr ⟨cq.symm,hs,prime.squarefree⟩
    have both (p : ℕ) : splitsInKummer a (k*q) p ↔
        splitsInKummer a k p ∧ splitsInKummer a q p := by
      rw [splitsInKummer_iff_forall_primeFactors sq, Nat.primeFactors_mul hs.ne_zero prime.ne_zero,
        prime.primeFactors,splitsInKummer_iff_forall_primeFactors hs]
      simp only [Finset.mem_union,Finset.mem_singleton]
      constructor
      · rintro ⟨e,f,g⟩
        exact ⟨⟨e,f,fun j hj => g j (.inl hj)⟩,g q (.inr rfl)⟩
      · rintro ⟨⟨e,f,g⟩,z⟩
        exact ⟨e,f,fun j hj => hj.elim (g j) (fun e => e.symm ▸ z)⟩
    have h1 := ih hF' hk hs cf
    have h2 := ih hF' (hk.mul odd) sq (fun p hp => (cf p hp).mul_right
      ((Nat.coprime_primes (hF' p hp).1 prime).mpr (fun e => out (e ▸ hp))))
    have sub' : kept a n r (k*q) F ⊆ kept a n r k F :=
      fun p h => ⟨h.1,((both _).mp h.2.1).1,h.2.2⟩
    have diff : kept a n r k (insert q F) = kept a n r k F \ kept a n r (k*q) F := by
      ext p
      simp only [kept, Set.mem_sdiff, Set.mem_ofPred_eq, both, Finset.forall_mem_insert]
      tauto
    rw [diff, Finset.prod_insert out]
    have d := h1.sdiff h2 sub'
    rw [proportion_mul prime cq] at d
    convert d using 1
    ring

#print axioms one_level
#print axioms kept_density

end
end NumberTheory.PrimitiveRoots.Progressions
