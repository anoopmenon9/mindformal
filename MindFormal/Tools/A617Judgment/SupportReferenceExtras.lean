import MindFormal.Tools.A617Judgment.SupportPolynomials
import MindFormal.Tools.A617Judgment.EpisodeCoefficientIntegrals
set_option linter.style.header false

namespace MindFormal.A617Judgment.SupportLearning.SlowParameters
noncomputable section
open Set MeasureTheory Matrix Episodes
open scoped BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable
variable {d : ℕ} [NeZero d] (P : SlowParameters)

omit [NeZero d]

/-- Primary and background baseline values are computed to be zero by
the entire affine block, rather than imposed on the learned native bank. -/
theorem reference_extra (reward : Fin 2 → Fin d → ℝ)
    (Q : Generator (Fin d)) (π : Fin d → ℝ) (ν A t : ℝ)
    (i : TrainingPort d) (hi : d ≤ i.val) (b : Fin 2) :
    P.reference reward Q π ν A t (.inr (i,b))=0 := by
  have hp : P.force reward (.inr (i,b))=0 := by
    simp only [force,RSpoly,not_lt.mpr hi,dite_false,smul_zero]
  have hc (j : Slow d) : P.coefficient (.inr (i,b)) j=0 := by
    rcases j with j|⟨j,c⟩
    · rfl
    · simp only [coefficient,RXpoly,RRpoly,not_lt.mpr hi,dite_false,smul_zero,add_zero,
        ite_self]
  have hF : P.averagedForce reward Q π ν A (.inr (i,b))=0 := by
    change Quadratic.average Q π ν P.rate A _=0
    rw [hp]
    exact (Quadratic.averageMap Q π ν P.rate A).map_zero
  have hM (j : Slow d) : P.averagedCoefficient Q π ν A (.inr (i,b)) j=0 := by
    change Quadratic.average Q π ν P.rate A _=0
    rw [hc j]
    exact (Quadratic.averageMap Q π ν P.rate A).map_zero
  have hy : Continuous (P.reference reward Q π ν A) :=
    matrixLearningCoordinates_continuous _ _ _
  have hiF : IntervalIntegrable (fun s ↦ P.averagedForce reward Q π ν A-
      P.averagedCoefficient Q π ν A *ᵥ P.reference reward Q π ν A s) volume 0 t := by
    apply Continuous.intervalIntegrable
    apply continuous_pi
    intro j
    exact continuous_const.sub (continuous_finsetSum _ fun k _ ↦
      continuous_const.mul ((continuous_apply k).comp hy))
  have he := congrFun (P.reference_integral reward Q π ν A t) (.inr (i,b))
  rw [intervalIntegral_eval hiF] at he
  simpa only [Pi.sub_apply,Matrix.mulVec,dotProduct,hF,hM,zero_mul,
    Finset.sum_const_zero,sub_zero,intervalIntegral.integral_zero] using he

end
end MindFormal.A617Judgment.SupportLearning.SlowParameters
