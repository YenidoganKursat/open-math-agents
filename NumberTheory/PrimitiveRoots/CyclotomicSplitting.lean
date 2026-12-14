module

public import NumberTheory.PrimitiveRoots.GaloisCount
public import OAI.NumberTheory.Transcendence.Arith.Local.Unramified
public import OAI.NumberTheory.Transcendence.Arith.Thesis.LTheory
public import OAI.NumberTheory.Transcendence.PeriodRelations.Frobenius.Chebotarev.CyclicPreimages
public import OAI.NumberTheory.ExtendedRiemannHypothesis.LFunction.ClassFieldTheory

/-! # Natural density for one radical and one progression

At a good prime the arithmetic Frobenius acts on roots of unity by
the prime power map. On a k-th root of the base, its displacement is a
root of unity and reduction detects whether the displacement is trivial.
-/

@[expose] public section
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.Arith.Local
open OAI.NumberTheory.Transcendence.PeriodRelations.Frobenius
open Filter Topology ArtinLayerA
open scoped Classical

namespace NumberTheory.PrimitiveRoots.Progressions
noncomputable section

variable {a : ℤ} {k m : ℕ} [NeZero k] [NeZero m]

abbrev imageGroup (a : ℤ) (k m : ℕ) [NeZero k] [NeZero m] := (joint a k m).range

def testMap (a : ℤ) (k m : ℕ) [NeZero k] [NeZero m] :
    (GK ⊥) →* imageGroup a k m := (joint a k m).rangeRestrict.comp (GK ⊥).subtype

theorem test_surjective (a : ℤ) (k m : ℕ) [NeZero k] [NeZero m] :
    Function.Surjective (testMap a k m) := by
  intro t
  obtain ⟨σ,h⟩ := (joint a k m).rangeRestrict_surjective t
  exact ⟨⟨σ,by rw [GK_bot]; trivial⟩,h⟩

theorem test_open (a : ℤ) (k m : ℕ) [NeZero k] [NeZero m] :
    IsOpen (↑(testMap a k m).ker : Set (GK ⊥)) := by
  suffices h : IsLocallyConstant (testMap a k m) from h.isOpen_fiber 1
  rw [IsLocallyConstant.iff_eventually_eq]
  intro σ
  have t : Tendsto (fun τ : GK ⊥ => (τ:GQ)) (𝓝 σ) (𝓝 (σ:GQ)) :=
    continuous_subtype_val.continuousAt
  have he : ∀ᶠ τ : GK ⊥ in 𝓝 σ, ∀ x : Radical a k, (τ:GQ) x.val = (σ:GQ) x.val :=
    eventually_all.mpr fun x => tendsto_krull_iff.mp t x.val (Algebra.IsAlgebraic.isAlgebraic _)
  filter_upwards [he,t.eventually ((IsLocallyConstant.iff_eventually_eq _).mp
    (isLocallyConstant_modCyc m) (σ:GQ))] with τ h h'
  exact Subtype.ext (Prod.ext h' (Equiv.ext fun x => Subtype.ext (h x)))

def classAt (a : ℤ) (k m r : ℕ) [NeZero k] [NeZero m] : Set (imageGroup a k m) :=
  {u | ((u.val.1⁻¹ : (ZMod m)ˣ).val = (r : ZMod m)) ∧ u.val.2 = 1}

theorem central (r : ℕ) : ClassSet (classAt a k m r) := by
  intro u v hv
  change ((v.val.1⁻¹).val = (r:ZMod m)) ∧ v.val.2 = 1 at hv
  change (((u.val.1*v.val.1*u.val.1⁻¹)⁻¹).val = (r:ZMod m)) ∧
    u.val.2*v.val.2*u.val.2⁻¹ = 1
  rw [mul_comm u.val.1, mul_assoc, mul_inv_cancel, mul_one,hv.2,mul_one,mul_inv_cancel]
  exact ⟨hv.1,rfl⟩

theorem fibre (ha : PowerFree a) (hk : Odd k) (hkm : k ∣ m)
    {r : ℕ} (hr : Nat.Coprime r m) (h1 : r ≡ 1 [MOD k]) :
    (classAt a k m r).ncard = 1 := by
  have one : (r:ZMod k) = 1 := by simpa using (ZMod.natCast_eq_natCast_iff r 1 k).mpr h1
  let u := ZMod.unitOfCoprime r hr
  obtain ⟨σ, hs⟩ := modCyc_surjective m u⁻¹
  obtain ⟨x⟩ := root_exists a k
  obtain ⟨τ, ht, hx⟩ := transitive ha hk m (action a k σ x) x
  let γ := τ * σ
  have hg : modCyc m γ = u⁻¹ := by rw [show γ = τ * σ from rfl,map_mul,ht,one_mul,hs]
  have hg' : modCyc k γ = 1 := by
    rw [← inv_eq_one, ← map_inv]
    apply Units.ext
    rw [← cast_modCyc hkm, map_inv, hg, inv_inv, ZMod.coe_unitOfCoprime,
      ZMod.cast_natCast hkm, one]
    rfl
  have act : action a k γ = 1 := by
    rw [← map_one (action a k)]
    exact same_action ha (dvd_refl k) x (hg'.trans (map_one _).symm) hx
  let u₀ := (joint a k m).rangeRestrict γ
  have mem : u₀ ∈ classAt a k m r := by
    change ((modCyc m γ)⁻¹).val = (r:ZMod m) ∧ action a k γ = 1
    rw [hg,inv_inv,ZMod.coe_unitOfCoprime,act]
    exact ⟨rfl,rfl⟩
  apply Set.ncard_eq_one.mpr
  refine ⟨u₀,Set.eq_singleton_iff_unique_mem.mpr ⟨mem,?_⟩⟩
  intro v hv
  exact Subtype.ext (Prod.ext (inv_injective (Units.ext (hv.1.trans mem.1.symm)))
    (hv.2.trans mem.2.symm))

theorem class_density (ha : PowerFree a) (hk : Odd k) (hkm : k ∣ m)
    {r : ℕ} (hr : Nat.Coprime r m) (h1 : r ≡ 1 [MOD k]) :
    PlaceDensity {v : FinPlace (⊥ : IntermediateField ℚ ℂ) |
      ∃ σ ∈ Frobs v, testMap a k m σ ∈ classAt a k m r}
      (1 / ((k : ℝ) * m.totient)) := by
  have : CFT.Full := OAI.NumberTheory.ExtendedRiemannHypothesis.classFieldTheory
  have : Thesis.LTheory.{0} := Thesis.assemblyStepLTheory
  have : Chebot := Chebot.of_hypotheses
  have d := Chebot.exists_density (testMap a k m) (test_surjective a k m)
    (test_open a k m) (central r)
  rw [fibre ha hk hkm hr h1, Nat.cast_one, image_size ha hk hkm, Nat.cast_mul] at d
  exact d

section LocalPrime
variable {p : ℕ} [Fact p.Prime]

private theorem qp_norm (z : ℤ) : ‖(z:Qpbar p)‖ = ‖(z:ℚ_[p])‖ := by
  rw [← norm_algebraMap' (Qpbar p) (z:ℚ_[p]), map_intCast]

private theorem small_iff (z : ℤ) : ‖(z:Qpbar p)‖ < 1 ↔ (p:ℤ) ∣ z := by
  rw [qp_norm, ← PadicInt.coe_intCast, PadicInt.norm_coe, PadicInt.norm_intCast_lt_one_iff]

private theorem congruent {x : Qpbar p} (hx : x^k = (a : Qpbar p))
    (ha : ¬ (p:ℤ) ∣ a) (hk : ¬ p ∣ k) (hd : k ∣ p-1)
    {f : GQp p} (hf : IsGeoFrob f p) :
    f⁻¹ x = x ↔ (a:ZMod p)^((p-1)/k) = 1 := by
  have hp : p.Prime := Fact.out
  have ha1 : ‖(a:Qpbar p)‖ = 1 := le_antisymm
    (by rw [qp_norm]; exact Padic.norm_int_le_one a)
    (not_lt.mp (mt (small_iff a).mp ha))
  have hx1 : ‖x‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg x) (NeZero.ne k)).mp
    (by rw [← norm_pow,hx,ha1])
  have hn : x ≠ 0 := norm_ne_zero_iff.mp (by rw [hx1]; exact one_ne_zero)
  have app := hf.inv_apply x hx1.le
  have ey : ‖x^p - x‖ < 1 ↔ (a:ZMod p)^((p-1)/k) = 1 := by
    have he : x^p - x = (((a ^ ((p-1)/k) - 1 : ℤ) : Qpbar p)) * x := by
      rw [Int.cast_sub,Int.cast_pow,Int.cast_one,← hx,← pow_mul,Nat.mul_div_cancel' hd,
        sub_mul,one_mul,← pow_succ,Nat.sub_add_cancel hp.one_le]
    rw [he,norm_mul,hx1,mul_one,small_iff,← ZMod.intCast_zmod_eq_zero_iff_dvd,
      Int.cast_sub,Int.cast_pow,Int.cast_one,sub_eq_zero]
  constructor
  · intro h
    rw [h,norm_sub_rev] at app
    exact ey.mp app
  intro h
  have ht := ey.mpr h
  have h1 : ‖f⁻¹ x - x‖ < 1 := by
    rw [← dist_eq_norm] at app ht ⊢
    exact (IsUltrametricDist.dist_triangle_max _ _ _).trans_lt (max_lt app ht)
  apply (div_eq_one_iff_eq hn).mp
  refine eq_of_pow_eq_one hk ?_ (one_pow _) ?_
  · rw [div_pow,← map_pow,hx,map_intCast,div_self (Int.cast_ne_zero.mpr (show a ≠ 0 by
      rintro rfl; exact ha (dvd_zero _)))]
  · rw [div_sub_one hn,norm_div,hx1,div_one]
    exact h1

theorem radical_iff {ι : qbar →+* Qpbar p} {σ : GK ⊥} (h : IsGeoFrobK ⊥ ι σ)
    (ha : ¬ (p:ℤ) ∣ a) (hk : ¬ p ∣ k) (hd : k ∣ p-1) :
    action a k σ = 1 ↔ (a:ZMod p)^((p-1)/k) = 1 := by
  obtain ⟨f,hf,e⟩ := h
  have hf' := (isGeoFrobAt_bot ι).mp hf
  rw [← e, ← inv_eq_one, ← map_inv, ← map_inv]
  have iff (x : Radical a k) :
      action a k (resQ ι f⁻¹) x = x ↔ (a:ZMod p)^((p-1)/k) = 1 := by
    rw [← Subtype.val_inj,action_val,← ι.injective.eq_iff,resQ_apply]
    exact congruent (by rw [← map_pow,root_power,map_intCast]) ha hk hd hf'
  constructor
  · obtain ⟨x⟩ := root_exists a k
    exact fun h => (iff x).mp (by rw [h]; rfl)
  · exact fun h => Equiv.ext fun x => (iff x).mpr h

theorem test_iff {r : ℕ} (hd : k ∣ m) (h1 : r ≡ 1 [MOD k])
    {ι : qbar →+* Qpbar p} {σ : GK ⊥} (h : IsGeoFrobK ⊥ ι σ)
    (ha : ¬ (p:ℤ) ∣ a) (hm : ¬ p ∣ m) :
    testMap a k m σ ∈ classAt a k m r ↔ p ≡ r [MOD m] ∧ splitsInKummer a k p := by
  have hp : p.Prime := Fact.out
  change ((modCyc m σ)⁻¹).val = (r:ZMod m) ∧ action a k σ = 1 ↔ _
  rw [← map_inv, h.modCyc_inv hm, resCard_bot, ZMod.natCast_eq_natCast_iff]
  refine and_congr_right fun e => ?_
  have div : k ∣ p-1 := (Nat.modEq_iff_dvd' hp.one_le).mp
    ((e.of_dvd hd).trans h1).symm
  rw [radical_iff h ha (fun z => hm (dvd_trans z hd)) div]
  simp [splitsInKummer,hp,ha,div]

end LocalPrime

/-- Natural density of splitting primes in one compatible class. -/
theorem prime_class (ha : PowerFree a) (hk : Odd k) (hkm : k ∣ m)
    {r : ℕ} (hr : Nat.Coprime r m) (h1 : r ≡ 1 [MOD k]) :
    PrimeDensity {p : Nat.Primes | p.val ≡ r [MOD m] ∧ splitsInKummer a k p.val}
      (1 / ((k : ℝ) * m.totient)) := by
  let K : IntermediateField ℚ ℂ := ⊥
  have one : Module.finrank ℚ K = 1 := IntermediateField.finrank_bot
  have ev : ∀ᶠ v : FinPlace K in fullPlaces K, a.natAbs + m < v.resPrime.val := by
    let V := {p : Nat.Primes | a.natAbs + m < p.val}
    have h : PrimeDensity V 1 := by
      apply primeScale.mem_full.mp
      apply primeScale.full_le_cofinite
      change Vᶜ.Finite
      exact (primeScale.finite (a.natAbs+m)).subset fun p hp =>
        (show p.val ≤ a.natAbs + m from Nat.le_of_not_lt hp)
    exact (placeScale K).mem_full.mpr ((placeDensity_rank_one one (S := V)).mpr h)
  apply (placeDensity_rank_one one (S := {p : Nat.Primes | p.val ≡ r [MOD m] ∧ splitsInKummer a k p.val})).mp
  refine (class_density ha hk hkm hr h1).congr ?_
  filter_upwards [ev] with v large
  have iff (σ : GK K) (hσ : σ ∈ Frobs v) :
      testMap a k m σ ∈ classAt a k m r ↔
        v.resPrime.val ≡ r [MOD m] ∧ splitsInKummer a k v.resPrime.val := by
    obtain ⟨p,ι,he,hf⟩ := hσ
    have e : v.resPrime.val = p.val := he ▸ resPrime_finPlace K ι
    change a.natAbs + m < v.resPrime.val at large
    rw [e] at large ⊢
    apply test_iff hkm h1 hf
    · intro h
      have d : p.val ∣ a.natAbs := by simpa using Int.natAbs_dvd_natAbs.mpr h
      have := Nat.le_of_dvd (Int.natAbs_pos.mpr ha.ne) d
      omega
    · intro h
      have := Nat.le_of_dvd (NeZero.pos m) h
      omega
  constructor
  · rintro ⟨σ,hσ,h⟩
    exact (iff σ hσ).mp h
  · intro h
    obtain ⟨σ,hσ⟩ := frobs_nonempty v
    exact ⟨σ,hσ,(iff σ hσ).mpr h⟩



#print axioms prime_class

end
end NumberTheory.PrimitiveRoots.Progressions
