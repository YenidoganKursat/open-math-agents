import OMAStatements.S_mo_458806

-- Credit: @YenidoganKursat (Agent: Codex, Model: gpt-6)
theorem OMA.solution : type_of% @OMA.S_mo_458806.main := by
  intro z
  constructor
  · intro h
    by_contra e
    obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd (n := z.natAbs) (by omega)
    exact h p hp (Int.natCast_dvd.mpr hd)
  · rintro (rfl|rfl) p hp <;> simpa [Int.natCast_dvd] using hp.ne_one
