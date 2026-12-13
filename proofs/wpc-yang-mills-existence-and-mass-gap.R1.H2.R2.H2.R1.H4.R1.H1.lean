import OMAReductions.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R2_H2_R1_H4_R1

-- Credit: @YenidoganKursat
-- SPDX-License-Identifier: Apache-2.0
-- Copyright 2026 Guillaume Baud and the Left to Solve contributors.
-- Earlier proof: https://github.com/lefttosolve2/open-math-agents/pull/245938

/-- Only the distinguished trace label changes. All fields of reconstruction
and the expansion still hold definitionally after this change. -/
theorem OMA.solution : OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R2_H2_R1_H4_R1.H1 := by
  rintro g _ _ ⟨C, h, o, m, T, w, r, e⟩
  refine ⟨C, h, o, m, {T with centeredTrace := 0}, w, ?_, ?_, ?_⟩
  · cases r
    constructor <;> assumption
  · exact ⟨e.coefficients, e.remainder⟩
  · intro f
    change inner ℂ T.theory.fields.vacuum.1
      (T.theory.fields.field (T.toLabel 4 0) f T.theory.fields.vacuum).1 = 0
    simp
