import MindFormal.Example.A617Judgment.EpisodeTuning
import MindFormal.Example.A617Judgment.EpisodePaddedParameters
import MindFormal.Example.A617Judgment.EpisodeOccupationBounds
import MindFormal.Tools.A617Judgment.EpisodeTrainingScale
import MindFormal.Example.A617Judgment.EpisodeScaledAcquisition
set_option linter.style.header false

/-! The finite time/noise schedule is connected to N3's exact computed
certificate, including every Poisson coordinate and both writers. -/
namespace MindFormal.A617Judgment.EpisodeFamily
noncomputable section
open Episodes
open scoped BigOperators NNReal
variable {N : ℕ} (P : Parameters) (Q : Generator (Fin N)) (d : Fin N → ℝ)

def paddedAcquisitionPrice (U T bx bw : ℝ) (q : ℝ≥0) (z : Forcing (Fin N) → ℝ) : ℝ :=
  min 1 (PageReductions.Flat.tubePrice (N+1) P.sx P.sW bx bw T +
    ∑ j,16*(q : ℝ)*(Quadratic.bound (Quadratic.normalizedSolution Q d P.activity.ν
      P.rate (amplitude P U) (forcing j)) (amplitude P U))^2*T/(z j)^2)

theorem padded_scaled_acquisition_error {dose R bx bw U Kw X : ℝ}
    (hdose : 0 < dose) (hR : 0 < R) (hbx : 0 < bx) (hbw : 0 < bw)
    (hA : 0 ≤ amplitude P U) (hU : 0 ≤ U) :
    paddedAcquisitionError (retune P (dose/R^4) (bx/R^3) (bw/R^3)
      (by positivity) (by positivity) (by positivity)) Q d U (R^4) Kw X bx bw (fun _ ↦ R^3) ≤
    Real.exp (dose*matrixBound P X (N+1))*
      (dose*(forceError P U X (activityError P U Kw X bx (N+1))+
        matrixError P U X (activityError P U Kw X bx (N+1)) (N+1)*learnedCeiling P Q d U)+
        dose*occupationCoefficient P Q d U*(2*poissonBound P Q d U/R^4+1/R)+bw) := by
  change Real.exp ((dose/R^4)*matrixBound P X (N+1)*R^4)*
    ((dose/R^4)*R^4*(forceError P U X (activityError P U Kw X bx (N+1))+
      matrixError P U X (activityError P U Kw X bx (N+1)) (N+1)*learnedCeiling P Q d U)+
      (dose/R^4)*(forceOccupation P Q d U (fun _ ↦ R^3)+
        2*matrixOccupation P Q d U (fun _ ↦ R^3)*learnedCeiling P Q d U)+bw) ≤ _
  have hD : dose/R^4*R^4 = dose := div_mul_cancel₀ _ (pow_ne_zero _ (ne_of_gt hR))
  have he : dose/R^4*matrixBound P X (N+1)*R^4 = dose*matrixBound P X (N+1) := by field_simp
  rw [he,hD]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  have hh := mul_le_mul_of_nonneg_left (full_occupation_bound P Q d U hA hU
    (show 0 ≤ R^3 by positivity)) (show 0 ≤ dose/R^4 by positivity)
  have heq : (dose/R^4)*
      (((1-P.β)*U+P.β+2*((N : ℝ)*(1-P.β)+P.β)*learnedCeiling P Q d U)*
        (2*poissonBound P Q d U+R^3)) =
      dose*occupationCoefficient P Q d U*(2*poissonBound P Q d U/R^4+1/R) := by
    unfold occupationCoefficient
    field_simp
  rw [heq] at hh
  linarith

theorem padded_scaled_acquisition_price {dose R bx bw U : ℝ}
    (hdose : 0 < dose) (hR : 0 < R) (hbx : 0 < bx) (hbw : 0 < bw) (q : ℝ≥0) :
    paddedAcquisitionPrice (retune P (dose/R^4) (bx/R^3) (bw/R^3)
      (by positivity) (by positivity) (by positivity)) Q d U (R^4) bx bw q (fun _ ↦ R^3) =
    min 1 (PageReductions.Flat.tubePrice (N+1) (bx/R^3) (bw/R^3) bx bw (R^4)+
      poissonPriceCoefficient P Q d U q/R^2) := by
  unfold paddedAcquisitionPrice
  congr 2
  change (∑ j : Forcing (Fin N), 16*(q : ℝ)*
    (Quadratic.bound (Quadratic.normalizedSolution Q d P.activity.ν P.rate
      (amplitude P U) (forcing j)) (amplitude P U))^2*R^4/(R^3)^2) = _
  unfold poissonPriceCoefficient
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  field_simp

end
end MindFormal.A617Judgment.EpisodeFamily
