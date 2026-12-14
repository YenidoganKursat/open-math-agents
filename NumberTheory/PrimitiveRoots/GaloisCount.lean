module

public import Mathlib
public import OAI.NumberTheory.Transcendence.Arith.Local.ModCyc
public import FormalConjecturesProofs.Artin.ArtinERH
import all FormalConjecturesProofs.Artin.KummerDegrees

/-! # Counting simultaneous cyclotomic and radical conditions

For odd k the binomial stays irreducible over every cyclotomic field.
Adjoining the k-th roots of an integer to a cyclotomic field of conductor
divisible by k therefore gives precisely k choices over each unit.
-/

@[expose] public section
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.Arith.Local
open Polynomial Filter Topology
open scoped Classical

namespace NumberTheory.PrimitiveRoots.Progressions
noncomputable section

def PowerFree (a : ℤ) : Prop := ¬ ∃ d : ℤ, ∃ i : ℕ, 1 < i ∧ a = d^i

theorem PowerFree.ne {a : ℤ} (h : PowerFree a) : a ≠ 0 :=
  fun e => h ⟨0,2,by decide, by simp [e]⟩

abbrev Radical (a : ℤ) (k : ℕ) := ↥(nthRootsFinset k (a : qbar))

variable {a : ℤ} {k m : ℕ} [NeZero k] [NeZero m]

theorem root_power (x : Radical a k) : (x.val : qbar)^k = (a : qbar) :=
  (mem_nthRootsFinset (NeZero.pos k) _).mp x.property

theorem roots_size (ha : PowerFree a) (k : ℕ) [NeZero k] :
    Nat.card (Radical a k) = k := by
  let : DecidableEq qbar := Classical.decEq _
  have z := isPrimitiveRoot_tateRoot k
  have ne : (a:qbar) ≠ 0 := Int.cast_ne_zero.mpr ha.ne
  rw [Nat.card_eq_fintype_card, Fintype.card_coe, nthRootsFinset]
  exact (Multiset.toFinset_card_of_nodup (z.nthRoots_nodup ne)).trans
    ((z.card_nthRoots _).trans (ite_eq_left_iff.mpr (fun h => False.elim (h
      (IsAlgClosed.exists_pow_nat_eq _ (NeZero.pos k))))))

theorem root_exists (a : ℤ) (k : ℕ) [NeZero k] : Nonempty (Radical a k) := by
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_pow_nat_eq (a:qbar) (NeZero.pos k)
  exact ⟨⟨x, (mem_nthRootsFinset (NeZero.pos k) _).mpr hx⟩⟩

def onRadical (a : ℤ) (k : ℕ) [NeZero k] (σ : GQ) (x : Radical a k) : Radical a k :=
  ⟨σ x.val, (mem_nthRootsFinset (NeZero.pos k) _).mpr (by
    rw [← map_pow, root_power, map_intCast])⟩

def action (a : ℤ) (k : ℕ) [NeZero k] : GQ →* Equiv.Perm (Radical a k) where
  toFun σ :=
    { toFun := onRadical a k σ
      invFun := onRadical a k σ.symm
      left_inv := fun _ => Subtype.ext (σ.symm_apply_apply _)
      right_inv := fun _ => Subtype.ext (σ.apply_symm_apply _) }
  map_one' := Equiv.ext fun _ => Subtype.ext rfl
  map_mul' _ _ := Equiv.ext fun _ => Subtype.ext rfl

def joint (a : ℤ) (k m : ℕ) [NeZero k] [NeZero m] :
    GQ →* (ZMod m)ˣ × Equiv.Perm (Radical a k) := (modCyc m).prod (action a k)

theorem action_val (σ : GQ) (x : Radical a k) :
    (action a k σ x).val = σ x.val := rfl

theorem act_fixed {σ : GQ} (h : modCyc k σ = 1) {x : qbar} (hx : x^k = 1) :
    σ x = x := by
  have e : modCyc k σ = modCyc k (1 : GQ) := by rw [h, map_one]
  rw [modCyc_spec σ hx, e, ← modCyc_spec (1 : GQ) hx]
  rfl

theorem same_action (ha : PowerFree a) (hkm : k ∣ m) (x : Radical a k) {σ τ : GQ}
    (h : modCyc m σ = modCyc m τ) (he : σ x.val = τ x.val) :
    action a k σ = action a k τ := by
  have hc : modCyc k σ = modCyc k τ := Units.ext (by
    rw [← cast_modCyc hkm, ← cast_modCyc hkm, h])
  have hx : x.val ≠ 0 := by
    intro hz
    have H := root_power x
    rw [hz, zero_pow (NeZero.ne k)] at H
    exact Int.cast_ne_zero.mpr ha.ne H.symm
  apply Equiv.ext
  intro y
  have r : (y.val / x.val)^k = 1 := by
    rw [div_pow,root_power,root_power, div_self (Int.cast_ne_zero.mpr ha.ne)]
  have e : σ (y.val / x.val) = τ (y.val / x.val) := by
    rw [modCyc_spec σ r, modCyc_spec τ r, hc]
  rw [map_div₀, map_div₀, he] at e
  exact Subtype.ext ((div_left_inj₀ ((map_ne_zero_iff τ τ.injective).mpr hx)).mp e)

theorem transitive (ha : PowerFree a) (hk : Odd k) (m : ℕ) [NeZero m] (x y : Radical a k) :
    ∃ σ : GQ, modCyc m σ = 1 ∧ σ x.val = y.val := by
  let F := IntermediateField.adjoin ℚ ({tateRoot m} : Set qbar)
  let : IsCyclotomicExtension {m} ℚ F :=
    ArtinLayerA.isCyclotomic_adjoin_primRoot (NeZero.pos m) (isPrimitiveRoot_tateRoot m)
  have irr : Irreducible (X^k - C (a:F)) := by
    apply irreducible_X_pow_sub_C_of_odd hk
    intro p hp hd
    have ht : p ≠ 2 := by
      rintro rfl
      exact (Nat.not_even_iff_odd.mpr hk) (even_iff_two_dvd.mpr hd)
    exact ArtinLayerA.not_pow_in_cyclotomic_of_odd_prime (NeZero.pos m) hp ht
      (fun r h => ha ⟨r,p,hp.one_lt,h.symm⟩)
  have hpoly (z : Radical a k) : minpoly F z.val = X^k - C (a:F) :=
    minpoly.eq_of_irreducible_of_monic irr (by simp [root_power z])
      (monic_X_pow_sub_C _ (NeZero.ne k)) |>.symm
  have co : IsConjRoot F y.val x.val := (hpoly y).trans (hpoly x).symm
  obtain ⟨u, hu⟩ := co.exists_algEquiv
  let σ : GQ := u.restrictScalars ℚ
  refine ⟨σ, ?_, hu⟩
  rw [modCyc_eq_iff (isPrimitiveRoot_tateRoot m)]
  have eq := u.commutes (⟨tateRoot m,IntermediateField.mem_adjoin_simple_self ℚ _⟩ : F)
  have H := modCyc_spec (1 : GQ) (isPrimitiveRoot_tateRoot m).pow_eq_one
  rw [map_one] at H
  exact (show σ (tateRoot m) = tateRoot m from eq).trans H

theorem image_size (ha : PowerFree a) (hk : Odd k) (hkm : k ∣ m) :
    Nat.card (joint a k m).range = k * m.totient := by
  obtain ⟨x⟩ := root_exists a k
  let q := joint a k m
  let f : q.range → Radical a k × (ZMod m)ˣ := fun u => (u.val.2 x,u.val.1)
  have inj : Function.Injective f := by
    intro u v
    obtain ⟨σ,rfl⟩ := q.rangeRestrict_surjective u
    obtain ⟨τ,rfl⟩ := q.rangeRestrict_surjective v
    intro eq
    have e1 : modCyc m σ = modCyc m τ := congrArg Prod.snd eq
    have e2 : action a k σ x = action a k τ x := congrArg Prod.fst eq
    exact Subtype.ext (Prod.ext e1 (same_action ha hkm x e1 (congrArg Subtype.val e2)))
  have sur : Function.Surjective f := by
    rintro ⟨y,u⟩
    obtain ⟨σ,he⟩ := modCyc_surjective m u
    obtain ⟨τ,ht,hy⟩ := transitive ha hk m (action a k σ x) y
    refine ⟨q.rangeRestrict (τ * σ),Prod.ext (Subtype.ext hy) ?_⟩
    change modCyc m (τ * σ) = u
    rw [map_mul,ht,one_mul,he]
  rw [Nat.card_congr (Equiv.ofBijective f ⟨inj,sur⟩), Nat.card_prod, roots_size ha,
    Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]

#print axioms image_size

end
end NumberTheory.PrimitiveRoots.Progressions
