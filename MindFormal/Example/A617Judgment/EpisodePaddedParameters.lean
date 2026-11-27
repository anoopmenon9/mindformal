import MindFormal.Example.A617Judgment.EpisodeAcquisitionNumerics
set_option linter.style.header false

namespace MindFormal.A617Judgment.EpisodeFamily
noncomputable section
open Set MeasureTheory Matrix Episodes
open scoped NNReal BigOperators
variable {N : ℕ}

def paddedAcquisitionError (P : Parameters) (Q : Generator (Fin N)) (d : Fin N → ℝ)
    (U T Kw X bx bw : ℝ) (z : Forcing (Fin N) → ℝ) : ℝ :=
  Real.exp (P.m*matrixBound P X (N+1)*T)*
    (P.m*T*(forceError P U X (activityError P U Kw X bx (N+1))+
      matrixError P U X (activityError P U Kw X bx (N+1)) (N+1)*learnedCeiling P Q d U)+
    P.m*(forceOccupation P Q d U z+2*matrixOccupation P Q d U z*learnedCeiling P Q d U)+bw)

structure PaddedAcquisitionCertificate (P : Parameters) (Q : Generator (Fin N))
    (d : Fin N → ℝ) (T : ℝ) where
  U : ℝ
  Kw : ℝ
  X : ℝ
  bx : ℝ
  bw : ℝ
  z : Forcing (Fin N) → ℝ
  U_pos : 0 < U
  Kw_pos : 0 < Kw
  bx_pos : 0 < bx
  bw_pos : 0 < bw
  z_pos : ∀ j, 0 < z j
  amplitude_pos : 0 < amplitude P U
  activity_cap : 1 - P.activity.g + 2*bx < X
  quiet_cap : X < 2
  input_clearance : ((N+1 : ℕ) : ℝ)*Kw*X < U
  relation_cap : learnedCeiling P Q d U + paddedAcquisitionError P Q d U T Kw X bx bw z < Kw


variable (P : Parameters) (Q : Generator (Fin N)) (d : Fin N → ℝ)
    {U Kw X bx bw : ℝ} (z : Forcing (Fin N) → ℝ)

theorem padded_acquisition_terms_nonneg (hU : 0 ≤ U) (hA : 0 ≤ amplitude P U)
    (hKw : 0 ≤ Kw) (hX : 0 ≤ X) (hbx : 0 ≤ bx)
    (hclear : ((N + 1 : ℕ) : ℝ) * Kw * X < U) :
    0 ≤ activityError P U Kw X bx (N+1) ∧
    0 ≤ forceError P U X (activityError P U Kw X bx (N+1)) ∧
    0 ≤ matrixError P U X (activityError P U Kw X bx (N+1)) (N+1) ∧
    0 ≤ matrixBound P X (N+1) ∧ 0 ≤ learnedCeiling P Q d U ∧
    0 ≤ matrixOccupation P Q d U z ∧ 0 ≤ forceOccupation P Q d U z := by
  have hden : 0 < P.activity.σ+U-((N+1 : ℕ) : ℝ)*Kw*X := by linarith [P.activity.σ_pos]
  have hβ : 0 ≤ P.β := P.β_pos.le
  have hζ : 0 ≤ 1-P.β := sub_nonneg.mpr P.β_lt_one.le
  have hdx : 0 ≤ activityError P U Kw X bx (N+1) := by unfold activityError; positivity
  have hF : 0 ≤ forceError P U X (activityError P U Kw X bx (N+1)) := by
    unfold forceError
    positivity
  have hM : 0 ≤ matrixError P U X (activityError P U Kw X bx (N+1)) (N+1) := by
    unfold matrixError
    positivity
  have hL : 0 ≤ matrixBound P X (N+1) := by unfold matrixBound; positivity
  have hJA : 0 ≤ matrixOccupation P Q d U z := by
    unfold matrixOccupation occupationRX occupationX
    positivity
  have hJF : 0 ≤ forceOccupation P Q d U z := by
    unfold forceOccupation occupationRS occupationRX
    positivity
  exact ⟨hdx,hF,hM,hL,norm_nonneg _,hJA,hJF⟩

theorem paddedAcquisitionError_nonneg (hU : 0 ≤ U) (hA : 0 ≤ amplitude P U)
    (hKw : 0 ≤ Kw) (hX : 0 ≤ X) (hbx : 0 ≤ bx) (hbw : 0 ≤ bw)
    (hclear : ((N + 1 : ℕ) : ℝ) * Kw * X < U) {T : ℝ} (hT : 0 ≤ T) :
    0 ≤ paddedAcquisitionError P Q d U T Kw X bx bw z := by
  obtain ⟨_,hF,hM,_,hK,hJA,hJF⟩ :=
    padded_acquisition_terms_nonneg P Q d z hU hA hKw hX hbx hclear
  have hm : 0 ≤ P.m := P.m_pos.le
  unfold paddedAcquisitionError
  positivity

theorem paddedAcquisitionError_mono (hU : 0 ≤ U) (hA : 0 ≤ amplitude P U)
    (hKw : 0 ≤ Kw) (hX : 0 ≤ X) (hbx : 0 ≤ bx) (hbw : 0 ≤ bw)
    (hclear : ((N + 1 : ℕ) : ℝ) * Kw * X < U) {S T : ℝ} (hS : 0 ≤ S) (hST : S ≤ T) :
    paddedAcquisitionError P Q d U S Kw X bx bw z ≤
      paddedAcquisitionError P Q d U T Kw X bx bw z := by
  obtain ⟨_,hF,hM,hL,hK,hJA,hJF⟩ :=
    padded_acquisition_terms_nonneg P Q d z hU hA hKw hX hbx hclear
  have hm : 0 ≤ P.m := P.m_pos.le
  have hD := add_nonneg hF (mul_nonneg hM hK)
  have hJ := add_nonneg hJF
    (mul_nonneg (mul_nonneg (show (0 : ℝ) ≤ 2 by norm_num) hJA) hK)
  unfold paddedAcquisitionError
  apply mul_le_mul
  · exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hST (mul_nonneg hm hL))
  · exact add_le_add (add_le_add
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hST hm) hD) le_rfl) le_rfl
  · positivity
  · exact (Real.exp_pos _).le

end
end MindFormal.A617Judgment.EpisodeFamily
