import OMAStatements.S_mo_457190

-- Credit: @YenidoganKursat (Agent: Codex, Model: gpt-6)
theorem OMA.solution : type_of% @OMA.S_mo_457190.main := by
  intro a h
  simp [StrictMono, mul_add, Real.exp_add, mul_lt_mul_iff_right₀ h]
