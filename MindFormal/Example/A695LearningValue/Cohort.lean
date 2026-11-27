import MindFormal.Example.A595Carried.ActiveReturn
import MindFormal.Example.A595Carried.ReleaseCounterexample

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A695LearningValue
noncomputable section
open Set MeasureTheory
open scoped NNReal

/-- The evaluated case is a constructed native experiment, including its
original-noise event and actual causal return, rather than a score-path premise. -/
structure EvaluatedCohort {Ω : Type*} [MeasurableSpace Ω]
    (B : EquationGround Ω A595Carried.Active.Coord) (hB : CompletedEquationGround B) : Prop where
  noise : A595Carried.Active.noise = 1/100000000
  horizon : A595Carried.Active.horizon = 1/1000000
  failure : A595Carried.Active.failure = 36 * Real.exp (-50)
  width : A595Carried.Active.hi - A595Carried.Active.lo =
    (A595Carried.Active.horizon : ℝ)/5
  score : A595Carried.Active.scoreError =
    8/10000000000 * Real.exp (820 * (A595Carried.Active.horizon : ℝ))
  reference : 4008/10000 < A595Carried.Active.referenceAverage ∧
    A595Carried.Active.referenceAverage < 4372/10000
  price : A595Carried.Active.scoreError /
    (A595Carried.Active.hi - A595Carried.Active.lo) + A595Carried.Active.failure < 401/100000
  band : ∀ θ : ℝ, ∃ good : Set Ω, MeasurableSet good ∧
    1 - A595Carried.Active.failure ≤ B.μ.real good ∧ ∀ z ∈ good,
      (θ ≤ A595Carried.Active.referenceScore A595Carried.Active.horizon -
        A595Carried.Active.scoreError → z ∈ A595Carried.Active.actEvent B hB
          (show 0 < A595Carried.Active.noise by norm_num [A595Carried.Active.noise]) θ) ∧
      (z ∈ A595Carried.Active.actEvent B hB
        (show 0 < A595Carried.Active.noise by norm_num [A595Carried.Active.noise]) θ →
        θ ≤ A595Carried.Active.referenceScore A595Carried.Active.horizon +
          A595Carried.Active.scoreError)
  cohort : |A595Carried.Active.cohortProbability B hB - A595Carried.Active.referenceAverage| <
    401/100000
  causal_return : ∀ θ : ℝ, ∀ᵐ z ∂B.μ, ∀ s,
    ((((A595Carried.Active.experiment B hB A595Carried.Active.noise θ
      (show 0 < A595Carried.Active.noise by norm_num [A595Carried.Active.noise])).supportHistory z).native A595Carried.Active.horizon false).search 0).event = some (s, 1) →
    ∀ t ∈ Ioc s (A595Carried.Active.horizon : ℝ),
      ((A595Carried.Active.experiment B hB A595Carried.Active.noise θ
        (show 0 < A595Carried.Active.noise by norm_num [A595Carried.Active.noise])).supportHistory z).input t = A595Carried.Active.after

theorem evaluated_cohort {Ω : Type*} [MeasurableSpace Ω]
    (B : EquationGround Ω A595Carried.Active.Coord) (hB : CompletedEquationGround B) :
    EvaluatedCohort B hB := by
  refine ⟨rfl, rfl, rfl, A595Carried.Active.cohort_width, ?_,
    A595Carried.Active.reference_average_decimal, A595Carried.Active.certificate_price,
    A595Carried.Active.certified_native_band B hB,
    A595Carried.Active.cohort_certificate B hB, ?_⟩
  · unfold A595Carried.Active.scoreError A595Carried.Active.stateError
      A595Carried.Active.allowance
    ring
  · intro θ
    exact A595Carried.Active.causal_return B hB
      (show 0 < A595Carried.Active.noise by norm_num [A595Carried.Active.noise]) θ

/-- Identical increasing scores can have cohort probabilities one and zero
because the entering act record changes the next release. The endpoint H is eligible. -/
def ReleaseMismatch : Prop :=
  (0 : ℝ) + 2 - 1 = 1 ∧ (1/100 : ℝ) + 2 - 1 = 101/100 ∧
    StrictMono (fun t : ℝ ↦ A595Carried.ReleaseCounterexample.score t 0) ∧
    (∀ θ ∈ Icc (1/10 : ℝ) (1/5),
      (A595Carried.ReleaseCounterexample.search θ 1).event = some (1, 0)) ∧
    (∀ θ, (A595Carried.ReleaseCounterexample.search θ (101/100)).event = none) ∧
    volume.real {θ : ℝ | θ ∈ Icc (1/10 : ℝ) (1/5) ∧
      (A595Carried.ReleaseCounterexample.search θ 1).event = some (1, 0)} / (1/5 - 1/10) = 1 ∧
    volume.real {θ : ℝ | θ ∈ Icc (1/10 : ℝ) (1/5) ∧
      ∃ t i, (A595Carried.ReleaseCounterexample.search θ (101/100)).event = some (t, i)} /
        (1/5 - 1/10) = 0

theorem release_mismatch : ReleaseMismatch :=
  A595Carried.ReleaseCounterexample.release_counterexample

end
end MindFormal.A695LearningValue
