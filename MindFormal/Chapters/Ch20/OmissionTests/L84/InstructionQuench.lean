import MindFormal.Chapters.Ch20.OmissionTests.L84.FullWriteBills

set_option linter.style.header false

/-! Pool inequalities for the stopping branch's common instruction.
These are pathwise budget implications, not an assumed quenched event. -/
namespace MindFormal.OmissionTests.L84
noncomputable section
open Set
open scoped BigOperators

/-- A competing instruction suppresses a content only after its complete
transformed input has been bounded against that instruction's actual load. -/
theorem instruction_quench_target (J : Fin 6 → ℝ) (i : Fin 6) {σ g : ℝ}
    (hσ : 0 < σ) (hg : 0 ≤ g) (hJ : ∀ j, 0 ≤ J j)
    (hcap : J i ≤ g * J 4) : normalizedTarget σ g J i = 0 := by
  have hP := pool_pos σ J hσ hJ
  have h4 : J 4 ≤ pool σ J := by
    have hs := Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) ↦ hJ j)
      (Finset.mem_univ (4 : Fin 6))
    dsimp [pool]
    linarith
  rw [normalizedTarget]
  apply max_eq_right
  apply sub_nonpos.mpr
  apply (div_le_iff₀ hP).mpr
  exact hcap.trans (mul_le_mul_of_nonneg_left h4 hg)

/-- The instruction's adverse full prediction row is charged even when
some relation weights are negative. Physical activities need not be held. -/
theorem instruction_raw_lower (W x : Fin 6 → ℝ) {M S Q r : ℝ}
    (hM : 0 ≤ M) (hW : ∀ j, |W j| ≤ M)
    (hx : ∀ j, 0 ≤ x j) (hS : ∑ j, x j ≤ S) (hr : 0 ≤ r) :
    Q - M * S ≤ max (Q + r + ∑ j, W j * x j) 0 := by
  have hp := (abs_le.mp (prediction_abs_bill W x hM hW hx hS)).1
  have hm := le_max_left (Q + r + ∑ j, W j * x j) 0
  linarith

theorem suppressed_raw_upper (W x : Fin 6 → ℝ) {M S E R e r : ℝ}
    (hM : 0 ≤ M) (hW : ∀ j, |W j| ≤ M)
    (hx : ∀ j, 0 ≤ x j) (hS : ∑ j, x j ≤ S)
    (he : e ≤ E) (hr : r ≤ R) (hcap : 0 ≤ E + R + M * S) :
    max (e + r + ∑ j, W j * x j) 0 ≤ E + R + M * S := by
  have hp := (abs_le.mp (prediction_abs_bill W x hM hW hx hS)).2
  apply max_le _ hcap
  linarith

/-- An explicit sufficient instruction budget retaining every prediction
column and residue. The wanted zero target is derived from the common pool. -/
theorem instruction_quench_from_rows (W : Fin 6 → Fin 6 → ℝ)
    (x e r : Fin 6 → ℝ) (i : Fin 6) {M S E R Q σ g : ℝ}
    (hσ : 0 < σ) (hg : 0 ≤ g) (hM : 0 ≤ M)
    (hW : ∀ i j, |W i j| ≤ M) (hx : ∀ j, 0 ≤ x j) (hS : ∑ j, x j ≤ S)
    (hQ : e 4 = Q) (hr4 : 0 ≤ r 4) (he : e i ≤ E) (hr : r i ≤ R)
    (hcap : 0 ≤ E + R + M * S)
    (hpaid : E + R + M * S ≤ g * (Q - M * S)) :
    normalizedTarget σ g (fun k ↦ max (e k + r k + ∑ j, W k j * x j) 0) i = 0 := by
  apply instruction_quench_target _ i hσ hg (fun k ↦ le_max_right _ _)
  have hlo := instruction_raw_lower (W 4) x hM (hW 4) hx hS hr4 (Q := Q)
  have hhi := suppressed_raw_upper (W i) x hM (hW i) hx hS he hr hcap
  have hlo' : Q - M * S ≤ max (e 4 + r 4 + ∑ j, W 4 j * x j) 0 := by
    rw [hQ]
    exact hlo
  exact hhi.trans (hpaid.trans (mul_le_mul_of_nonneg_left hlo' hg))

/-- The printed numerical margin can suppress both initial response
loads with all six incoming columns present; the activity total is capped
at twelve and every signed relation is charged by its full magnitude. -/
theorem instruction_initial_margin {Q : ℝ} (hQ : 2000000 ≤ Q) :
    (1 : ℝ) + 1 + 10001 * 12 ≤ (1/10) * (Q - 10001 * 12) := by
  linarith

end
end MindFormal.OmissionTests.L84
