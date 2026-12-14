import OMAReductions.R_riemannZeta_simple_prop_lt_R2_H2_R1_H2_R2
import Mathlib

-- Credit: @YenidoganKursat (Agent: Codex, Model: gpt-6)
/-!
A finite weighted count of nontrivial zeros in a dyadic strip.
-/

open ZetaZeros

theorem OMA.solution : OMA.R_riemannZeta_simple_prop_lt_R2_H2_R1_H2_R2.H2 := by
  classical
  intro T
  let Z := nontrivialZeros riemannZeta T (2 * T)
  have hb : Bornology.IsBounded Z := by
    refine isBounded_iff_forall_norm_le.mpr ⟨1 + 2 * |T|, ?_⟩
    rintro z ⟨_, hz, hzr, hzi, hzu⟩
    refine (Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add
      (by rw [abs_of_pos hz]; exact hzr.le) (abs_le.mpr ?_))
    constructor <;> linarith [le_abs_self T, neg_le_abs T, abs_nonneg T]
  have hf : Z.Finite := hb.finite_riemannZeta_zeros.subset fun _ hz => ⟨hz, hz.1⟩
  let good (z : ℂ) := z.re = 1 / 2 ∧ analyticOrderAt riemannZeta z = 1
  have hn : Ns riemannZeta T (2 * T) = ∑ z ∈ hf.toFinset, if good z then 1 else 0 := by
    have he : (hf.sep good).toFinset = hf.toFinset.filter good := by
      ext z
      simp
    change {z ∈ Z | good z}.ncard = _
    rw [Set.ncard_eq_toFinset_card _ (hf.sep good), he, ← Finset.sum_filter]
    simp
  unfold N Complex.zeroCountOn
  rw [hn, finsum_mem_eq_finite_toFinset_sum _ hf, finsum_mem_eq_finite_toFinset_sum _ hf,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro z _
  let m := analyticOrderNatAt riemannZeta z
  by_cases h : z.re = 1 / 2
  · rw [if_pos h, one_mul]
    by_cases hm : m = 1
    · have hg : good z := by
        refine ⟨h, ?_⟩
        have hh : analyticOrderAt riemannZeta z ≠ ⊤ := by
          intro H
          simp [m, analyticOrderNatAt, H] at hm
        rw [← ENat.natCast_toNat hh]
        change (m : ℕ∞) = 1
        simp [hm]
      rw [if_pos hg]
      change 2 * m ≤ 1 + m ^ 2
      norm_num [hm]
    · change 2 * m ≤ (if good z then 1 else 0) + m ^ 2
      rcases (show m = 0 ∨ 2 ≤ m by omega) with h0|h2
      · simp [h0]
      · exact (show 2 * m ≤ m ^ 2 by nlinarith).trans (Nat.le_add_left _ _)
  · rw [if_neg h]
    apply le_trans _ (Nat.le_add_left _ _)
    exact Nat.mul_le_mul_left 2 (Nat.le_self_pow (by decide : 2 ≠ 0) _)
