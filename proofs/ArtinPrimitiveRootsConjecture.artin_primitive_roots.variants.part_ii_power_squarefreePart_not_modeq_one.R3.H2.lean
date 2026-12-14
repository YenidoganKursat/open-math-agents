import OMAReductions.R_ArtinPrimitiveRootsConjecture_artin_primitive_roots_variants_part_ii_power_squarefreePart_not_modeq_one_R3
import Mathlib

-- Credit: @YenidoganKursat (Agent: Codex, Model: gpt-6)
/-!
Exact order and excluded congruence classes for a positive exponent.
-/

open ArtinPrimitiveRootsConjecture

theorem OMA.solution : OMA.R_ArtinPrimitiveRootsConjecture_artin_primitive_roots_variants_part_ii_power_squarefreePart_not_modeq_one_R3.H2 := by
  intro b m hm
  ext p
  change (p.Prime ∧ orderOf ((↑(b ^ m) : ℤ) : ZMod p) = p - 1) ↔
    (p.Prime ∧ orderOf ((b : ℤ) : ZMod p) = p - 1) ∧ _
  push_cast
  rw [orderOf_pow' _ hm.ne']
  constructor
  · rintro ⟨hp, he⟩
    haveI : Fact p.Prime := ⟨hp⟩
    have hpos : 0 < p - 1 := by have := hp.two_le; omega
    have hle : p - 1 ≤ orderOf (b : ZMod p) := he ▸ Nat.div_le_self _ _
    have hne : (b : ZMod p) ≠ 0 := by
      intro h
      have ht := pow_orderOf_eq_one (b : ZMod p)
      rw [h] at ht hle
      rw [zero_pow (hpos.trans_le hle).ne'] at ht
      exact zero_ne_one ht
    have eq := Nat.le_antisymm (Nat.le_of_dvd hpos (ZMod.orderOf_dvd_card_sub_one hne)) hle
    rw [eq] at he
    have hc : (p - 1).Coprime m := Nat.coprime_iff_gcd_eq_one.mpr
      ((Nat.div_eq_self.mp he).resolve_left hpos.ne')
    refine ⟨⟨hp, eq⟩, ?_⟩
    intro q hq hd
    exact (Nat.Prime.not_coprime_iff_dvd.mpr
      ⟨q, (Nat.mem_primeFactors.mp hq).1, hd, (Nat.mem_primeFactors.mp hq).2.1⟩) hc
  · rintro ⟨⟨hp, he⟩, hx⟩
    have hc : m.Coprime (p - 1) := Nat.coprime_of_dvd fun q hq hd =>
      hx q (Nat.mem_primeFactors.mpr ⟨hq, hd, hm.ne'⟩)
    exact ⟨hp, by rw [he, hc.symm.gcd_eq_one, Nat.div_one]⟩
