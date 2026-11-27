import MindFormal.Example.A617Judgment.EpisodeCalibrationBudget
set_option linter.style.header false

namespace MindFormal.A617Judgment.EpisodeFamily
noncomputable section
open Episodes PageReductions.Query
open scoped NNReal
variable {N : ℕ} [NeZero N] {Q : Generator (Fin N)} {d : Fin N → ℝ}

omit [NeZero N] in
theorem TrainingRead.delta_nonneg (C : TrainingRead Q d) : 0 ≤ C.delta := by
  have hX : 0 ≤ C.D.X := by linarith [C.D.activity_cap,C.P.activity.g_lt_one,C.D.bx_pos]
  exact acquisitionError_nonneg C.P Q d C.D.z C.D.U_pos.le C.D.amplitude_pos.le
    C.D.Kw_pos.le hX C.D.bx_pos.le C.D.bw_pos.le C.D.input_clearance C.T.coe_nonneg

omit [NeZero N] in
theorem TrainingRead.Ex_nonneg (C : TrainingRead Q d) : 0 ≤ C.Ex := by
  have hX : 0 ≤ C.J.X := by
    linarith [C.J.activity_cap,C.P.activity.g_lt_one,C.D.bx_pos,C.J.bq_pos]
  have hF := force_nonneg (flat (N := N) C.P) C.P.activity.σ_pos.le hX C.J.K1_pos.le
  have hm : 0 ≤ C.P.m := C.P.m_pos.le
  have hσ : 0 < C.P.activity.σ := C.P.activity.σ_pos
  have hbq : 0 < C.J.bq := C.J.bq_pos
  have hbw : 0 < C.J.bw := C.J.bw_pos
  have hd := C.delta_nonneg
  have hL : 0 < 1-rate N C.P.activity.σ C.J.M := sub_pos.mpr C.J.query_contract
  have hL0 : 0 < 1-N*C.J.K1/C.P.activity.σ := sub_pos.mpr C.J.blank_contract
  dsimp [TrainingRead.Ex,continuationActivityError,blankError,continuationMatrixError]
  positivity

end
end MindFormal.A617Judgment.EpisodeFamily
