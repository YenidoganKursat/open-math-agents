import OMAStatements.S_mo_321210

-- Credit: @YenidoganKursat (Agent: Codex, Model: gpt-6)
theorem OMA.solution : type_of% @OMA.S_mo_321210.main := by
  intro n A B
  simpa using Matrix.charpoly_mul_comm_of_le A B le_rfl
