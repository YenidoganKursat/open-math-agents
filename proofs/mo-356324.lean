import OMAStatements.S_mo_356324

-- Credit: @YenidoganKursat (Agent: Codex, Model: gpt-6)
open Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_356324.main := by
  intros
  rw [← diagonal_one, ← diagonal_smul, diagonal_sub, det_diagonal]
  rfl
