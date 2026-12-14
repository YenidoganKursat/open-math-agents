import OMAStatements.S_mo_75039

-- Credit: @YenidoganKursat (Agent: Codex, Model: gpt-6)
theorem OMA.solution : type_of% @OMA.S_mo_75039.main := by
  refine ⟨?_, 4, 5, by decide⟩
  intro i k h l
  interval_cases i <;> omega
