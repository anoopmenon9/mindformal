import MindFormal.Run.A595Carried.Episodes
import MindFormal.Tools.A595Carried.ShortHit

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A595Carried
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open scoped NNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

/-- This conclusion concerns every actual occurrence of the act, including
later slots after rivals and returns. A strict entering score gap makes its
probability tend to zero on shrinking windows of the complete native run. -/
theorem small_time_act (E : StateExperiment Ω N n T Λ J) (i : Fin N)
    (h0 : ∀ ω,E.mind.reads.output (physicalReadState i ((E.supportHistory ω).path 0))<
      E.mind.reads.actionBar) :
    Tendsto (fun k : ℕ ↦ E.ground.μ.real
      (ConditionalRoutes.answerEvent E 1 0 (1/(k+1:ℝ)) i)) atTop (𝓝 0) := by
  let := E.ground.probability
  let X := fun t ω ↦ E.mind.reads.output (physicalReadState i ((E.supportHistory ω).path t))
  have ha : StronglyAdapted E.ground.filtration X := by
    intro t
    exact ((E.mind.reads.output.continuous.comp (physicalReadState i).continuous).measurable.comp
      ((physicalBrownian_adapted_stopping E.own.data.toPhysicalNoiseData).1 t)).stronglyMeasurable
  have hc (ω) : Continuous fun t ↦ X t ω := by
    exact E.mind.reads.output.continuous.comp ((physicalReadState i).continuous.comp
      (E.supportHistory ω).path.continuous)
  have hp := short_hit_probability E.ground.μ X ha hc E.mind.reads.actionBar h0
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hp
    (fun _ ↦ measureReal_nonneg)
  intro k
  apply measureReal_mono (μ := E.ground.μ) (h₂ := measure_ne_top _ _)
  intro ω hω
  obtain ⟨j,t,ht,he⟩ := (ConditionalRoutes.answerEvent_iff_native E 1 0 _ i ω).mp hω
  have hq := ((((E.supportHistory ω).native 1 false).search j).attained t i he).2.2
  change 0≤E.mind.reads.guards false ((E.supportHistory ω).realPath t) i at hq
  have hs : E.mind.reads.actionBar≤E.mind.reads.output
      (physicalReadState i ((E.supportHistory ω).realPath t)) := by
    change 0≤(if E.mind.reads.outputs i=true then E.mind.reads.output
      (physicalReadState i ((E.supportHistory ω).realPath t))-E.mind.reads.actionBar else -1) at hq
    cases ho : E.mind.reads.outputs i
    · simp [ho] at hq
      norm_num at hq
    · simp only [ho,ite_true] at hq
      exact sub_nonneg.mp hq
  refine ⟨t.toNNReal,?_,?_⟩
  · apply Real.toNNReal_le_iff_le_coe.mpr
    simpa using ht.2
  · simpa only [X,PhysicalGlobalData.realPath,ContinuousMap.coe_mk] using hs

end
end MindFormal.A595Carried
