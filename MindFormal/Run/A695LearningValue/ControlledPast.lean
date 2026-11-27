import MindFormal.Run.A695LearningValue.ControlledGlobal
import MindFormal.Tools.DeterministicBrownianShift.ConditionalTube

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal Topology BigOperators

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

private theorem uniform_tube_measurable (H : ℝ≥0) (X : ℝ≥0 → Ω → ℝ)
    (hm : ∀ t ≤ H, Measurable (X t))
    (hc : ∀ ω, Continuous (fun t ↦ X t ω)) {b : ℝ} (hb : 0 ≤ b) :
    MeasurableSet {ω | ∀ t ≤ H, |X t ω| ≤ b} := by
  let Z (ω : Ω) : C(Icc (0:ℝ≥0) H,ℝ) :=
    ⟨fun t ↦ X t ω,(hc ω).comp continuous_subtype_val⟩
  have hZ : Measurable Z := ContinuousMap.measurable_iff_eval.mpr
    (fun t ↦ hm t t.property.2)
  have he : {ω | ∀ t ≤ H, |X t ω| ≤ b}={ω | ‖Z ω‖ ≤ b} := by
    ext ω
    change (∀ t ≤ H, |X t ω| ≤ b) ↔ ‖Z ω‖ ≤ b
    rw [ContinuousMap.norm_le (Z ω) hb]
    exact ⟨fun h t ↦ h t t.property.2,fun h t ht ↦ h ⟨t,bot_le,ht⟩⟩
  rw [he]
  exact measurableSet_le hZ.norm measurable_const

/-- A preparation tube uses only the original information through H.
Completion contributes only the common null-set extension; it does not
put the future source event into the preparation. -/
theorem admitted_control_tube_past_measurable (E : AdmittedExperiment Ω N n T Λ J)
    (H : ℝ≥0) (control : J → ℝ≥0 → ℝ) (hc : ∀ j, Continuous (control j))
    {b : ℝ} (hb : 0 ≤ b) :
    MeasurableSet[E.ground.filtration H]
      {ω | E.data.toPhysicalNoiseData.Good ω ∧ ∀ t ≤ H, ∀ c,
        |(E.data.toPhysicalNoiseData.globalData ω).driver t c-
          (∑ j, E.constant.matrix c j*control j t)| ≤
            (∑ j, |E.constant.matrix c j|)*b} := by
  classical
  let S := E.data.toPhysicalNoiseData
  have hg : MeasurableSet[S.filtration H] {ω | S.Good ω} :=
    (S.filtration.mono (bot_le : (0:ℝ≥0) ≤ H)) _
      (physicalBrownian_good_measurable S)
  have hm (t : ℝ≥0) (ht : t ≤ H) (c : CoordinateIndex (Fin N) n T Λ) :
      Measurable[S.filtration H] (fun ω ↦ (S.globalData ω).driver t c) := by
    have he : (fun ω ↦ (S.globalData ω).driver t c)=
        (fun ω ↦ if S.Good ω then S.driver.path t ω c else 0) := by
      funext ω
      dsimp [PhysicalNoiseData.globalData]
      split_ifs <;> rfl
    rw [he]
    exact Measurable.ite hg
      (((S.driver.adapted c t).measurable).mono (S.filtration.mono ht) le_rfl)
      measurable_const
  have he : {ω | S.Good ω ∧ ∀ t ≤ H, ∀ c,
        |(S.globalData ω).driver t c-(∑ j, E.constant.matrix c j*control j t)| ≤
          (∑ j, |E.constant.matrix c j|)*b} =
      {ω | S.Good ω} ∩ ⋂ c, {ω | ∀ t ≤ H,
        |(S.globalData ω).driver t c-(∑ j, E.constant.matrix c j*control j t)| ≤
          (∑ j, |E.constant.matrix c j|)*b} := by
    ext ω
    simp only [mem_ofPred_eq,mem_inter_iff,mem_iInter]
    constructor
    · rintro ⟨hg,hw⟩
      exact ⟨hg,fun c t ht ↦ hw t ht c⟩
    · rintro ⟨hg,hw⟩
      exact ⟨hg,fun t ht c ↦ hw c t ht⟩
  rw [he]
  refine hg.inter (MeasurableSet.iInter fun c ↦ ?_)
  exact @uniform_tube_measurable Ω (S.filtration H) H
    (fun t ω ↦ (S.globalData ω).driver t c-∑ j, E.constant.matrix c j*control j t)
    (fun t ht ↦ (hm t ht c).sub_const _)
    (fun ω ↦ ((continuous_apply c).comp (S.globalData ω).driver.continuous).sub
      (continuous_finsetSum _ (fun j _ ↦ (hc j).const_mul _))) _ (by positivity)

end
end MindFormal.A695LearningValue
