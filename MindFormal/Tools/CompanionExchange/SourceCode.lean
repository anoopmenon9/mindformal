import MindFormal.Tools.ContinuousSourceRestart
import MindFormal.Tools.CompanionNativeSupport.SourceSplit

set_option linter.style.header false

namespace MindFormal.CompanionExchange
noncomputable section
open Set MeasureTheory ProbabilityTheory DeterministicBrownianShift.Joint
open scoped NNReal

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {B : J → ℝ≥0 → Ω → ℝ}

def sourceCode (hB : BrownianFiltration μ ℱ B) (j : J) (ω : Ω) : C(ℝ≥0, ℝ) :=
  ⟨fun t ↦ continuousSource hB j t ω, continuousSource_continuous hB j ω⟩

theorem sourceCode_measurable (hB : BrownianFiltration μ ℱ B) (j : J) :
    Measurable (sourceCode hB j) :=
  ContinuousMap.measurable_iff_eval.mpr (continuousSource_measurable hB j)

theorem sourceCode_iIndep (hB : BrownianFiltration μ ℱ B) :
    iIndepFun (sourceCode hB) μ := by
  have hi : iIndepFun (fun j ω ↦ fun t ↦ continuousSource hB j t ω) μ := by
    apply hB.joint_independent.congr
    intro j
    filter_upwards [(hB.brownian j).mk_ae_forall_eq] with ω hω
    exact funext fun t ↦ (hω t).symm
  rw [iIndepFun_iff_iIndep]
  apply iIndep_of_iIndep_of_le hi.iIndep
  intro j
  change (borel C(ℝ≥0, ℝ)).comap (sourceCode hB j) ≤ _
  rw [ContinuousMap.borel_eq_iSup_comap_eval, MeasurableSpace.comap_iSup]
  apply iSup_le
  intro t
  rw [MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_le_comap_of_eq_comp (fun w : ℝ≥0 → ℝ ↦ w t)
    (measurable_pi_apply t) rfl

end
end MindFormal.CompanionExchange
