import MindFormal.Chapters.Ch14.Transports
set_option linter.style.header false

/-! Increasing read units preserve the actual requirements, targets and
complete observation law. The only hold is composed-read admission. -/
namespace MindFormal.ReadRecalibration
noncomputable section
open Set MeasureTheory
open scoped NNReal
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]
variable (E : StateExperiment Ω N n T Λ J) (hO hY : ℝ → ℝ)
  (hOm : StrictMono hO) (hYm : StrictMono hY)
  (hOL : LocallyLipschitz (hO ∘ E.mind.reads.output))
  (hYL : LocallyLipschitz (hY ∘ E.mind.reads.attention))
  (hOB : ∀ R : ℝ, 0 ≤ R → ∃ K : ℝ≥0,
    LipschitzOnWith K (hO ∘ E.mind.reads.output) {z | ‖z.val‖ ≤ R})
  (hYB : ∀ R : ℝ, 0 ≤ R → ∃ K : ℝ≥0,
    LipschitzOnWith K (hY ∘ E.mind.reads.attention) {z | ‖z.val‖ ≤ R})
  (hOG : ∃ K : ℝ, 0 ≤ K ∧ ∀ z, |hO (E.mind.reads.output z)| ≤ K * (1 + ‖z.val‖))
  (hYG : ∃ K : ℝ, 0 ≤ K ∧ ∀ z, |hY (E.mind.reads.attention z)| ≤ K * (1 + ‖z.val‖))


local notation "E'" => experiment E hO hY hOm hYm hOL hYL hOB hYB hOG hYG

/-- Strictly increasing output units leave the requirement, including
infinite requirements, fixed at every value bank. -/
theorem requirement (v : Fin n → T → ℝ) :
    Choice.requirement E' v = Choice.requirement E v := by
  apply RevealedChoice.requirement_congr
  intro x _
  exact hOm.le_iff_le

/-- Recalibration leaves the own support, target and requirement unchanged
throughout the horizon; its native threshold tests and score orders are
`guard_test` and `score_order`, hence every priority argmax is preserved. -/
theorem own_quantities :
    ∀ᵐ ω ∂E.ground.μ, ∀ t : ℝ≥0, t ≤ E.horizon →
      let G := E.supportHistory ω
      let G' := (E').supportHistory ω
      G'.x t = G.x t ∧ G'.r t = G.r t ∧ G'.J t = G.J t ∧
      (∀ i, G'.target i t = G.target i t) ∧
      (∀ i, Choice.requirement E' (G'.v t i) = Choice.requirement E (G.v t i)) := by
  filter_upwards [own_state E hO hY hOm hYm hOL hYL hOB hYB hOG hYG,
    own_input_focus E hO hY hOm hYm hOL hYL hOB hYB hOG hYG] with ω hs hu t ht
  have hS : ((E').supportHistory ω).state t = (E.supportHistory ω).state t := by
    simpa only [PhysicalGlobalData.state, PhysicalGlobalData.realPath,
      ContinuousMap.coe_mk, Real.toNNReal_coe] using hs t ht
  obtain ⟨hin, hq⟩ := hu t ht
  have hJ : ((E').supportHistory ω).J t = (E.supportHistory ω).J t := by
    change assembledInputs E.mind.drift (((E').supportHistory ω).input t)
      (((E').supportHistory ω).pulse t) (((E').supportHistory ω).state t) =
        assembledInputs E.mind.drift ((E.supportHistory ω).input t)
          ((E.supportHistory ω).pulse t) ((E.supportHistory ω).state t)
    rw [hin, hq, hS]
  refine ⟨congrArg mindActivity hS, congrArg mindTrace hS, hJ, ?_, ?_⟩
  · intro i
    change normalizedTarget E.mind.activity.σ E.mind.activity.g
      (((E').supportHistory ω).J t) i =
        normalizedTarget E.mind.activity.σ E.mind.activity.g ((E.supportHistory ω).J t) i
    rw [hJ]
  · intro i
    rw [PhysicalGlobalData.v, hS]
    exact requirement E hO hY hOm hYm hOL hYL hOB hYB hOG hYG _

/-- Arbitrary admitted increasing recalibrations preserve both complete
timed records, not only their selected labels. -/
theorem complete_record_law :
    RevealedChoice.completeRecordLaw E' = RevealedChoice.completeRecordLaw E := by
  apply Measure.map_congr
  filter_upwards [own_records E hO hY hOm hYm hOL hYL hOB hYB hOG hYG] with ω hr
  funext c k
  exact hr E.horizon le_rfl c k

/-- The complete joint activity-path and two-clock record law is fixed. -/
theorem activity_record_law :
    RevealedChoice.activityRecordLaw E' = RevealedChoice.activityRecordLaw E := by
  apply Measure.map_congr
  filter_upwards [own_records E hO hY hOm hYm hOL hYL hOB hYB hOG hYG,
    own_quantities E hO hY hOm hYm hOL hYL hOB hYB hOG hYG] with ω hr hs
  apply Prod.ext
  · funext t i
    exact congrFun (hs ⟨t, t.property.1⟩ t.property.2).1 i
  · funext c k
    exact hr E.horizon le_rfl c k
end
end MindFormal.ReadRecalibration
