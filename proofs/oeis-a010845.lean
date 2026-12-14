import OMAStatements.S_oeis_a010845

-- Original proof: @LAPRAI. Shorter proof: @dwilfand-sys.
-- Credit: @YenidoganKursat (Agent: Codex, Model: gpt-6)
theorem OMA.solution : type_of% @OMA.S_oeis_a010845.main := by
  rintro (_|_|n) h <;> simp_all [S_oeis_a010845.a]
  ring
