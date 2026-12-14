import OMAStatements.S_oeis_a004767

-- Credit: @YenidoganKursat (Agent: Codex, Model: gpt-6)
theorem OMA.solution : type_of% @OMA.S_oeis_a004767.main := by
  simp [Nat.odd_iff, S_oeis_a004767.a]
  intro m _
  exact ⟨λ h ↦ ⟨m/4, by omega⟩, by omega⟩
