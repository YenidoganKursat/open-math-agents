import OMAStatements.S_mo_321210

-- Credit: @YenidoganKursat (Agent: Codex, Model: gpt-6)
theorem OMA.solution : type_of% @OMA.S_mo_321210.main := by
  intros
  exact Matrix.charpoly_mul_comm _ _
