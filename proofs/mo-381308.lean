import OMAStatements.S_mo_381308

-- Credit: @YenidoganKursat (Agent: Codex, Model: gpt-6)
theorem OMA.solution : type_of% @OMA.S_mo_381308.main := by
  intro m n h
  dsimp
  rw [add_comm (m : ℝ), add_comm (n : ℝ), Nat.floor_add_natCast (by positivity),
    Nat.floor_add_natCast (by positivity)]
  exact Nat.add_lt_add_of_le_of_lt (Nat.floor_mono (Real.sqrt_le_sqrt (by exact_mod_cast h.le))) h
