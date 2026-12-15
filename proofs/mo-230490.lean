import OMAStatements.S_mo_230490

-- Credit: @YenidoganKursat (Agent: Codex, Model: gpt-6)
theorem OMA.solution : type_of% @OMA.S_mo_230490.main := by
  intro K _ a x y h
  by_cases hx : x = 0
  · simp [hx, Ne.symm h]
  simp [hx, eq_div_iff hx, mul_comm]
