import OMAStatements.S_mo_455028

-- Credit: @YenidoganKursat (Agent: Codex, Model: gpt-6)
theorem OMA.solution : type_of% @OMA.S_mo_455028.main := by
  rintro _ _ _ _ _ _ h ⟨s, hs⟩
  exact h 3 (by norm_num) ⟨s, hs 3⟩
