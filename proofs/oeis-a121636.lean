import OMAStatements.S_oeis_a121636

-- Credit: @YenidoganKursat (Agent: Codex, Model: gpt-6)
theorem OMA.solution : type_of% @OMA.S_oeis_a121636.main := by
  rintro (_|_|_|_|_|n) h <;> simp_all [S_oeis_a121636.a, Nat.factorial_succ]
  ring
