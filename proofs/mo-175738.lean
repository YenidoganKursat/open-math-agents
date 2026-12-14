import OMAStatements.S_mo_175738

-- Credit: @YenidoganKursat (Agent: Codex, Model: gpt-6)
theorem OMA.solution : type_of% @OMA.S_mo_175738.main := by
  intro f
  have h : ∀ z : ZMod 4 × ZMod 2, z + z ≠ 0 → z + z = (2, 0) := by decide
  rw [show ((2,0) : ZMod 4 × ZMod 2) = (1,0) + (1,0) by decide, map_add]
  exact (h _ (by rw [← map_add, map_ne_zero_iff f f.injective]; decide)).trans (by decide)
