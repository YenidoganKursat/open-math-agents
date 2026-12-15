import OMAStatements.S_mo_208743

-- Credit: @YenidoganKursat (Agent: Codex, Model: gpt-6)
theorem OMA.solution : type_of% @OMA.S_mo_208743.main := by
  apply (eq_div_iff (two_ne_zero' ℝ)).mpr
  rw [mul_comm, ← integral_comp_abs (f := fun x : ℝ => Real.exp (-(x ^ 2)))]
  simpa using integral_gaussian 1
