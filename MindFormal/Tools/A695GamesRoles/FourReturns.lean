import MindFormal.Tools.A695GamesRoles.FourComparison
import MindFormal.Tools.A695GamesRoles.CornerPerformance

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A695GamesRoles
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal

/-- The declared strict sign read, actual free table and pre-experience
index in the deterministic comparison. The first reply is resistant. -/
theorem four_strict_replies :
    (∀ j, (fourRepliesH j=true ↔ 0 < fourMeansH j) ∧
      (fourRepliesS j=true ↔ 0 < fourMeansS j)) ∧
    (∀ j, fourPayoffsH j = if fourRepliesH j then 4 else -2) ∧
    (∀ j, fourPayoffsS j = 1) := by
  refine ⟨?_,?_,?_⟩
  · intro j
    fin_cases j <;> norm_num [fourRepliesH,fourRepliesS,fourMeansH,fourMeansS]
  · intro j
    fin_cases j <;> norm_num [fourPayoffsH,fourRepliesH]
  · intro j
    rfl

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {P : A630EncounterLaws.ScalarReference}

/-- The positive-Gaussian comparison pays the first loss and every
training return. The prediction probe and path score use distinct,
explicitly declared populations. This asserts the named comparison,
not equality to an unrestricted nonlinear learner. -/
theorem four_net_accuracy
    (DH : ZeroStartComparison μ P 2 (-1)) (DS : ZeroStartComparison μ P (-1) (-1))
    (hmH : ∀ j, Measurable (DH.contrast j)) (hmS : ∀ j, Measurable (DS.contrast j))
    (hg : P.gain=1) (hr : P.rhoMinus (C := Fin 2)=1/2)
    (hw : (contrastNoise P:ℝ) < 1/10000) (training : ℝ) :
    ((4:ℝ)+training <
      (∫ ω, finiteReturn (fun j ↦ {ω | 0 < DH.contrast j ω}) 4 2 4 ω ∂μ)+training) ∧
    ((∑ j ∈ Finset.range 4, ∫ ω, squaredLoss {ω | 0 < DS.contrast j ω} (1/10) ω ∂μ)/4 <
      (∑ j ∈ Finset.range 4, ∫ ω, squaredLoss {ω | 0 < DH.contrast j ω} (3/4) ω ∂μ)/4) ∧
    ((∫ ω, squaredLoss {ω | 0 < DH.contrast 0 ω} (1/10) ω ∂μ) <
      (∫ ω, squaredLoss {ω | 0 < DH.contrast 0 ω} (3/4) ω ∂μ)) := by
  have tests := four_gaussian_tests DH DS hg hr hw
  have hnet := corner_net_return DH hmH 4 2 1 training training 4
  have heH := corner_path_error DH hmH (3/4) 4
  have heS := corner_path_error DS hmS (1/10) 4
  have hc := common_probe μ (event := {ω | 0 < DH.contrast 0 ω}) ((hmH 0) (measurableSet_Ioi (a := (0:ℝ)))) (3/4) (1/10)
  change _ = ((3/4:ℝ)-DH.probability 0)^2-((1/10:ℝ)-DH.probability 0)^2 at hc
  rw [DH.first_reply (by norm_num)] at hc
  simp_rw [Fin.sum_univ_eq_sum_range] at hnet heH heS tests
  norm_num at hnet heH heS hc
  exact ⟨by linarith [tests.1],by linarith [tests.2.1],by nlinarith [tests.2.2]⟩

end
end MindFormal.A695GamesRoles
