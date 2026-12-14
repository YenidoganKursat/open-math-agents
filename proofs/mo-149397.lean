import OMAStatements.S_mo_149397

-- Credit: @YenidoganKursat (Agent: Codex, Model: gpt-6)
theorem OMA.solution : type_of% @OMA.S_mo_149397.main := by
  intro n hn X t ht
  haveI := NeZero.of_pos hn
  simpa using Finset.exists_le_of_sum_le (f := fun _ => t) (g := X)
    Finset.univ_nonempty (by simpa [mul_comm] using (le_div_iff₀ (by positivity)).mp ht)
