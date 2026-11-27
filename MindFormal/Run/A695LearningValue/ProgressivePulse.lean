import MindFormal.Run.PhysicalBrownianRun
import MindFormal.Run.PhysicalGlobalNative
import MindFormal.Tools.PredictableVersion

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {N n : ℕ}
  {T Λ J : Type*} [Fintype T] [Fintype Λ] [Fintype J]
  {𝒩 : NoiseCase Ω (CoordinateIndex (Fin N) n T Λ) J}

/-- Forgetting the physical sign proofs preserves progressiveness of the
actual complete state. All original coordinates remain in this process. -/
theorem physical_state_progressive (S : PhysicalNoiseData Ω N n T Λ J 𝒩) :
    Progressive S.filtration (fun t ω ↦ ((S.globalData ω).path t).val) := by
  intro H
  have hp := (physicalBrownian_adapted_stopping S).2.2.1 H
  exact (continuous_subtype_val.measurable.comp hp).stronglyMeasurable

/-- The actual focus pulse is progressive. On every finite horizon it is
the measurable pulse of that horizon's native adapted history; compatibility
with the global pulse is proved by native censoring. -/
theorem physical_pulse_progressive (S : PhysicalNoiseData Ω N n T Λ J 𝒩) :
    Progressive S.filtration (fun t ω ↦ (S.globalData ω).pulse t) := by
  intro H
  have hh := (physicalBrownian_adapted_stopping S).2.1 H
  have hm : Measurable[(inferInstance : MeasurableSpace (Iic H)).prod (S.filtration H)]
    (fun p : Iic H × Ω ↦
      historyPulse (S.pause true) (((S.globalData p.2).toFinite H).coupledHistory true).val
        (p.1 : ℝ≥0)) := by
    have ht : Measurable[(inferInstance : MeasurableSpace (Iic H)).prod (S.filtration H)]
        (fun p : Iic H × Ω ↦ ((p.1 : ℝ≥0) : ℝ)) :=
      measurable_coe_nnreal_real.comp (measurable_subtype_coe.comp measurable_fst)
    have hc : Measurable[(inferInstance : MeasurableSpace (Iic H)).prod (S.filtration H)]
        (fun p : Iic H × Ω ↦ (((S.globalData p.2).toFinite H).coupledHistory true).val) :=
      measurable_subtype_coe.comp ((measurable_pi_apply true).comp (hh.comp measurable_snd))
    exact historyPulse_joint_measurable.comp ((measurable_const.prodMk hc).prodMk ht)
  apply Measurable.stronglyMeasurable
  convert hm using 1
  funext p
  ext i
  exact physicalGlobal_pulse_eq (S.globalData p.2) H p.1
    ⟨(p.1 : ℝ≥0).coe_nonneg,p.1.property⟩ i

end
end MindFormal.A695LearningValue
