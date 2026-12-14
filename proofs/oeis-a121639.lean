import OMAStatements.S_oeis_a121639

-- Credit: @YenidoganKursat (Agent: Codex, Model: gpt-6)
theorem OMA.solution : type_of% @OMA.S_oeis_a121639.main := by
  rintro (_|_|_|_|_|_|_|n) h <;> simp_all [S_oeis_a121639.a, Nat.factorial_succ]
  ring
