import OMAStatements.S_mo_172405

-- Credit: @YenidoganKursat (Agent: Codex, Model: gpt-6)
theorem OMA.solution : type_of% @OMA.S_mo_172405.main := by
  intro G _ A x h
  exact ⟨1, ⟨x, h, x⁻¹, by simpa, mul_inv_cancel x⟩, x, h, one_mul x⟩
