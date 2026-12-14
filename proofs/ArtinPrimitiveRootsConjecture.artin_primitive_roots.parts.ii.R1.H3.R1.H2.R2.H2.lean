import OMAReductions.R_ArtinPrimitiveRootsConjecture_artin_primitive_roots_parts_ii_R1_H3_R1_H2_R2
import Mathlib

-- Credit: @YenidoganKursat (Agent: Codex, Model: gpt-6)
/-!
A complete set of q roots forces an injective progression index (p−1)/q.
-/

open Polynomial Finset Filter Real
open scoped Classical

private theorem divides_of_roots {a : ℤ} {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hc : Nat.card {z : ZMod p // z ^ q = (a : ZMod p)} = q) : q ∣ p - 1 := by
  haveI : Fact p.Prime := ⟨hp⟩
  by_contra h
  have hcop := hq.coprime_iff_not_dvd.mpr h
  let S := {z : ZMod p // z ^ q = (a : ZMod p)}
  have hinj : Function.Injective (fun _ : S => ()) := by
    intro u v _
    apply Subtype.ext
    have he : u.val ^ q = v.val ^ q := u.property.trans v.property.symm
    by_cases hv : v.val = 0
    · rw [hv, zero_pow hq.ne_zero] at he
      exact (show u.val = 0 by by_contra hne; exact (pow_ne_zero q hne) he).trans hv.symm
    have hd : orderOf (u.val / v.val) ∣ q := by
      apply orderOf_dvd_of_pow_eq_one
      rw [div_pow, he, div_self (pow_ne_zero q hv)]
    have hu : u.val ≠ 0 := by
      intro hu
      rw [hu, zero_pow hq.ne_zero] at he
      exact pow_ne_zero q hv he.symm
    have ho := Nat.dvd_gcd hd (ZMod.orderOf_dvd_card_sub_one (div_ne_zero hu hv))
    rw [hcop.gcd_eq_one] at ho
    exact (div_eq_one_iff_eq hv).mp (orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_one ho))
  have hle : Nat.card S ≤ 1 := by simpa using Nat.card_le_card_of_injective _ hinj
  exact (not_le_of_gt hq.one_lt) (hc ▸ hle)

theorem OMA.solution : OMA.R_ArtinPrimitiveRootsConjecture_artin_primitive_roots_parts_ii_R1_H3_R1_H2_R2.H2 := by
  intro a x q hq
  let S := x.primesLE.filter (fun p ↦ Nat.card {z : ZMod p // z ^ q = (a : ZMod p)} = q)
  have props (p : ℕ) (hp : p ∈ S) : p ≤ x ∧ 0 < p - 1 ∧ q ∣ p - 1 := by
    obtain ⟨h, he⟩ := mem_filter.mp hp
    obtain ⟨hpx, hpr⟩ := Nat.mem_primesLE.mp h
    exact ⟨hpx, by have := hpr.two_le; omega, divides_of_roots hpr hq he⟩
  have bound : S.card ≤ (Icc 1 (x / q)).card := by
    apply Finset.card_le_card_of_injOn (fun p => (p - 1) / q)
    · intro p hp
      obtain ⟨hpx, hpos, hd⟩ := props p hp
      exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hpos hd) hq.pos,
        Nat.div_le_div_right (by omega : p - 1 ≤ x)⟩
    · intro p hp r hr he
      obtain ⟨_, hpp, hdp⟩ := props p hp
      obtain ⟨_, hrp, hdr⟩ := props r hr
      have eq := congrArg (fun z : ℕ => z * q) he
      dsimp at eq
      rw [Nat.div_mul_cancel hdp, Nat.div_mul_cancel hdr] at eq
      omega
  rw [Nat.card_Icc, Nat.add_sub_cancel] at bound
  exact (Nat.le_div_iff_mul_le hq.pos).mp bound
