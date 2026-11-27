import MindTag
import MindFormal.Tools.A695GamesRoles.FourReturns

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A695GamesRoles
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators

/-- The specified four-read retained-value example: exact parameters,
strict deterministic comparison replies, positive-Gaussian witnesses on an
original source, net expected return including matched training totals,
and strictly worse scores on the common initial probe AND actual paths.
The all-moving physical transfer is the distinct MY1.7 obligation. -/
@[clause "19.17" 5]
theorem result_19_17_5_L697 {Ω J : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {B : J → ℝ≥0 → Ω → ℝ} (hB : BrownianFiltration μ ℱ B) (j₀ : J) :
    (∀ j, (fourRepliesH j=true ↔ 0 < fourMeansH j) ∧
      (fourRepliesS j=true ↔ 0 < fourMeansS j)) ∧
    ((∑ j, fourPayoffsH j)=10 ∧ (∑ j, fourPayoffsS j)=4) ∧
    (∃ P : A630EncounterLaws.ScalarReference,
      ∃ DH : ZeroStartComparison μ P 2 (-1),
      ∃ DS : ZeroStartComparison μ P (-1) (-1),
        P.gain=1 ∧ P.rhoMinus (C := Fin 2)=1/2 ∧ 0 < (contrastNoise P:ℝ) ∧
        (∀ j : Fin 4, DH.mean j=fourMeansH j ∧ DS.mean j=fourMeansS j) ∧
        (∀ training : ℝ,
          ((4:ℝ)+training <
            (∫ ω, finiteReturn (fun j ↦ {ω | 0 < DH.contrast j ω}) 4 2 4 ω ∂μ)+training) ∧
          ((∑ j ∈ Finset.range 4, ∫ ω, squaredLoss {ω | 0 < DS.contrast j ω} (1/10) ω ∂μ)/4 <
            (∑ j ∈ Finset.range 4, ∫ ω, squaredLoss {ω | 0 < DH.contrast j ω} (3/4) ω ∂μ)/4) ∧
          ((∫ ω, squaredLoss {ω | 0 < DH.contrast 0 ω} (1/10) ω ∂μ) <
            (∫ ω, squaredLoss {ω | 0 < DH.contrast 0 ω} (3/4) ω ∂μ)))) := by
  let : IsProbabilityMeasure μ := (hB.brownian j₀).isGaussianProcess.isProbabilityMeasure
  refine ⟨four_strict_replies.1,?_,?_⟩
  · norm_num [fourPayoffsH,fourPayoffsS,Fin.sum_univ_succ]
  · let P := fourParameters (1/1000) (by norm_num)
    let DH := brownianComparison hB P j₀ 2 (-1)
    let DS := brownianComparison hB P j₀ (-1) (-1)
    have hp := fourParameters_constants (by norm_num : (0:ℝ) < 1/1000)
    have hg : P.gain=1 := hp.1
    have hr : P.rhoMinus (C := Fin 2)=1/2 := hp.2.1
    refine ⟨P,DH,DS,hp.1,hp.2.1,?_,?_,?_⟩
    · rw [show (contrastNoise P:ℝ)=2*(1/1000)^2 from hp.2.2]
      norm_num
    · intro j
      have hh := four_encounter_arithmetic.1 j
      have hs := four_encounter_arithmetic.2.1 j
      simpa only [ZeroStartComparison.mean,hg,hr,one_mul] using And.intro hh hs
    · intro training
      apply four_net_accuracy DH DS
        (fun j ↦ (retainedContrast_measurable hB P j₀ _ _ j).mono (ℱ.le _) le_rfl)
        (fun j ↦ (retainedContrast_measurable hB P j₀ _ _ j).mono (ℱ.le _) le_rfl) hp.1 hp.2.1
      rw [show (contrastNoise P:ℝ)=2*(1/1000)^2 from hp.2.2]
      norm_num

end
end MindFormal.A695GamesRoles
