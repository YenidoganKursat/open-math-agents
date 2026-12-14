import OMAStatements.S_mo_412023

-- Credit: @YenidoganKursat (Agent: Codex, Model: gpt-6)
theorem OMA.solution : type_of% @OMA.S_mo_412023.main := by
  intro G _ k hk x
  have e := derivedSeries_antitone G hk
  rw [derivedSeries_one, commutator_eq_bot] at e
  rw [bot_unique e, Subgroup.mem_bot]
