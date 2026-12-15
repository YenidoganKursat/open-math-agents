import OMAStatements.S_mo_412640

-- Credit: @YenidoganKursat (Agent: Codex, Model: gpt-6)
theorem OMA.solution : type_of% @OMA.S_mo_412640.main := by
  intro x L h
  rw [intervalIntegral.integral_comp_add_left Real.sin, integral_sin, abs_div, abs_of_pos h]
  exact div_le_div_of_nonneg_right ((abs_sub _ _).trans
    (by linarith [Real.abs_cos_le_one (x+0), Real.abs_cos_le_one (x+L)])) h.le
