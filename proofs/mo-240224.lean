import OMAStatements.S_mo_240224

-- Credit: @YenidoganKursat (Agent: Codex, Model: gpt-6)
theorem OMA.solution : type_of% @OMA.S_mo_240224.main := by
  intro K _ f
  exact ⟨2 • f.toAddMonoidHom, by simp [two_mul], by norm_num⟩
