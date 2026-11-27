import MindFormal.Example.A695LearningValue.PriceNativeRead
import MindFormal.Tools.A695LearningValue.ConditionalLabels

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue.Price
noncomputable section
open Set MeasureTheory
open scoped NNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

theorem observedLabel_measurable (information priced : Bool) (view : Fin 2)
    (P : ReadBudget information) {noise : ℝ} (hn : 0 < noise)
    (G : EquationGround Ω Sources) (hG : CompletedEquationGround G) :
    Measurable (observedLabel information priced view P hn G hG) := by
  let S := (nativeExperiment information priced view P.s_positive hn G hG).data.toPhysicalNoiseData
  have hstate (t : ℝ) : Measurable (fun ω ↦ (S.globalData ω).state t) := by
    have hp := (physicalBrownian_adapted_stopping S).2.2.2.1
    exact continuous_subtype_val.measurable.comp
      ((ContinuousMap.measurable_eval t.toNNReal).comp hp)
  have hl {K : ℕ} (ι : Fin K → Fin 7) : Measurable (fun ω ↦
      activityLabel (S.globalData ω) (8+pulseLength) P.H_positive.le P.α ι) := by
    have hg : Measurable (fun ω ↦
        activityGuard (S.globalData ω) (8+pulseLength) P.H P.α ι) := by
      apply ContinuousMap.measurable_iff_eval.mpr
      intro t
      apply Measurable.of_eval
      intro i
      exact ((measurable_pi_apply (.inr (.inl (ι i)))).comp (hstate _)).sub_const _
    exact (compactNativeRecord_measurable_parameters P.H_positive.le
      (fun _ : Ω ↦ 0) (fun ω ↦ activityGuard (S.globalData ω) (8+pulseLength) P.H P.α ι)
      (fun _ _ _ ↦ 0) measurable_const hg measurable_const).snd
  cases information
  · exact hl concept
  · exact (measurable_of_countable hubEmbed).comp (hl (fun _ : Fin 1 ↦ hub))

def observedLaw (information priced : Bool) (view : Fin 2) (P : ReadBudget information)
    {noise : ℝ} (hn : 0 < noise) (G : EquationGround Ω Sources)
    (hG : CompletedEquationGround G) (ω : Ω) : PriceStatistics.Law (Fin 4) :=
  letI := G.probability
  ConditionalLabels.law (μ := G.μ) (G.filtration 8)
    (observedLabel information priced view P hn G hG) (Fin.last 3) ω

theorem observedLaw_mass (information priced : Bool) (view : Fin 2)
    (P : ReadBudget information) {noise : ℝ} (hn : 0 < noise)
    (G : EquationGround Ω Sources) (hG : CompletedEquationGround G) :
    ∀ᵐ ω ∂G.μ, ∀ i, (observedLaw information priced view P hn G hG ω).mass i=
      ConditionalLabels.raw (μ := G.μ) (G.filtration 8)
        (observedLabel information priced view P hn G hG) i ω := by
  let := G.probability
  exact ConditionalLabels.law_eq_raw _ (G.filtration.le _) _
    (observedLabel_measurable information priced view P hn G hG) _

end
end MindFormal.A695LearningValue.Price
