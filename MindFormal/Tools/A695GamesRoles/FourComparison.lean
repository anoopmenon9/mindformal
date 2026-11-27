import MindFormal.Tools.A695GamesRoles.BrownianLearner
import MindFormal.Tools.A695GamesRoles.GaussianSigns

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A695GamesRoles
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators

/-- The reset-free equal-exposure III corner. The duration gives a half
contrast retention; its noise is strictly positive and may be made small. -/
def fourParameters (ε : ℝ) (hε : 0 < ε) : A630EncounterLaws.ScalarReference where
  reset := 0
  traceRate := 1
  filterRate := 1
  horizon := 1
  cue := 1
  learning := 1
  duration := 2*Real.log 2
  blank := ε
  reset_nonnegative := le_rfl
  traceRate_positive := one_pos
  filterRate_positive := one_pos
  horizon_positive := one_pos
  cue_positive := one_pos
  learning_positive := one_pos
  duration_positive := mul_pos (by norm_num) (Real.log_pos (by norm_num))
  blank_positive := hε

theorem fourParameters_constants {ε : ℝ} (hε : 0 < ε) :
    (fourParameters ε hε).gain=1 ∧
    (fourParameters ε hε).rhoMinus (C := Fin 2)=1/2 ∧
    (contrastNoise (fourParameters ε hε) : ℝ)=2*ε^2 := by
  have hg : (fourParameters ε hε).gain=1 := by
    norm_num [A630EncounterLaws.ScalarReference.gain,A630EncounterLaws.acquisitionGain,
      A617Choice.Training.filterF,A617Choice.Training.filterG,fourParameters]
  refine ⟨hg,?_,rfl⟩
  unfold A630EncounterLaws.ScalarReference.rhoMinus
  norm_num [fourParameters,A630EncounterLaws.ScalarReference.commonMoment,
    A630EncounterLaws.ScalarReference.filter,A617Choice.Training.filterG,A617Choice.Training.filterF]
  rw [show -(1/2*(2*Real.log 2)) = -Real.log 2 by ring]
  rw [show -(Real.log 2) = Real.log ((2:ℝ)⁻¹) by rw [Real.log_inv]]
  rw [Real.exp_log (by positivity)]
  norm_num

/-- Nonempty positive-Gaussian witnesses for the named four-read
comparison on a supplied original finite Brownian ground. These are
comparison processes; the separate all-moving native transfer remains
responsible for actual nonlinear state, focus, releases and receipts. -/
theorem four_comparison_exists {Ω J : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
    {B : J → ℝ≥0 → Ω → ℝ} (hB : BrownianFiltration μ ℱ B) (j₀ : J) :
    ∃ P : A630EncounterLaws.ScalarReference,
      ∃ D_H : ZeroStartComparison μ P 2 (-1),
      ∃ D_S : ZeroStartComparison μ P (-1) (-1),
        P.gain=1 ∧ P.rhoMinus (C := Fin 2)=1/2 ∧
        0 < (contrastNoise P : ℝ) ∧
        (let pH := (∑ j : Fin 4, D_H.probability j)/4
         let pS := (∑ j : Fin 4, D_S.probability j)/4
         1/2 < pH ∧ 9/16-(1/2)*pH > 1/100+(4/5)*pS ∧
           0 < 221/400-(13/10)*D_H.probability 0) := by
  let P := fourParameters (1/1000) (by norm_num)
  let DH := brownianComparison hB P j₀ 2 (-1)
  let DS := brownianComparison hB P j₀ (-1) (-1)
  have hp := fourParameters_constants (by norm_num : (0:ℝ) < 1/1000)
  refine ⟨P,DH,DS,hp.1,hp.2.1,?_,?_⟩
  · rw [show (contrastNoise P:ℝ)=2*(1/1000)^2 from hp.2.2]
    norm_num
  · apply four_gaussian_tests DH DS hp.1 hp.2.1
    rw [show (contrastNoise P:ℝ)=2*(1/1000)^2 from hp.2.2]
    norm_num

end
end MindFormal.A695GamesRoles
