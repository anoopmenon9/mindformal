import MindFormal.Example.A630GameLearning.Outcome
import MindFormal.Example.A630GameLearning.EconomicRecord
import MindFormal.Example.A630GameLearning.Teaching

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A630GameLearning.Source
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld Page
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℝ≥0 mΩ} [ℱ.IsRightContinuous]
    {epsilon : ℝ} (he : epsilon∈Ioc (0:ℝ) (1/10000000))
    {B : GroupSources→ℝ≥0→Ω→ℝ} (hB : BrownianFiltration μ ℱ B)

/-- The two complete continuing native populations use the same original
Brownian family. Only the declared reminder preparation/stream differs. -/
structure Arms where
  reminder : PrimitiveGroup.NativeContinuation (group (μ:=μ) (ℱ:=ℱ) he.1 (armZ_bounds true)) hB
  reminderRegulator : reminder.Regulator
  control : PrimitiveGroup.NativeContinuation (group (μ:=μ) (ℱ:=ℱ) he.1 (armZ_bounds false)) hB
  controlRegulator : control.Regulator

theorem arms_exists (hnull : ∀ s : Set Ω,μ s=0 → MeasurableSet[ℱ 0] s) :
    Nonempty (Arms he hB) := by
  obtain ⟨r,⟨LR⟩⟩ := native_exists he.1 (armZ_bounds true) hB hnull
  obtain ⟨c,⟨LC⟩⟩ := native_exists he.1 (armZ_bounds false) hB hnull
  exact ⟨⟨r,LR,c,LC⟩⟩

variable {he hB} (A : Arms he hB)

theorem Arms.common_economics : ∀ᵐ ω ∂μ,
    economicRecord A.reminderRegulator ω=commonRecord ∧
      economicRecord A.controlRegulator ω=commonRecord := by
  filter_upwards [economicRecord_ae A.reminderRegulator he.2,
    economicRecord_ae A.controlRegulator he.2] with ω hr hc
  exact ⟨hr,hc⟩

theorem Arms.reminder_probability :
    1-Q epsilon≤(nextLaw he true A.reminderRegulator).real {canonicalNext true} :=
  next_probability he true A.reminderRegulator

theorem Arms.control_probability :
    1-Q epsilon≤(nextLaw he false A.controlRegulator).real {canonicalNext false} :=
  next_probability he false A.controlRegulator

theorem Arms.control_RR :
    (nextLaw he false A.controlRegulator).real {canonicalNext true}≤Q epsilon := by
  have hs : ({canonicalNext true} : Set NextRecord)⊆({canonicalNext false} : Set NextRecord)ᶜ := by
    intro y hy hn
    exact canonicalNext_ne ((Set.mem_singleton_iff.mp hy).symm.trans (Set.mem_singleton_iff.mp hn))
  have hh := measureReal_mono (μ:=nextLaw he false A.controlRegulator) hs
  rw [measureReal_compl (measurableSet_singleton _),probReal_univ] at hh
  linarith [A.control_probability]

theorem Arms.prediction_floor (prediction : Measure NextRecord) [IsProbabilityMeasure prediction] :
    1/2-Q epsilon ≤ max
      (totalVariation (nextLaw he true A.reminderRegulator) prediction)
      (totalVariation (nextLaw he false A.controlRegulator) prediction) :=
  common_prediction_floor _ _ prediction {canonicalNext true} (measurableSet_singleton _)
    A.reminder_probability A.control_RR

theorem Arms.laws_differ :
    nextLaw he true A.reminderRegulator≠nextLaw he false A.controlRegulator := by
  intro heq
  have hr := A.reminder_probability
  rw [heq] at hr
  linarith [A.control_RR,Q_small he]

/-- Any latent-state update family depending only on the common complete
economic record fails to reproduce both constructed native next records. -/
theorem Arms.no_record_reduction {X : Type*} [MeasurableSpace X]
    (initial : Measure X) (update : ℕ→EconomicRecord→Kernel X X)
    (response : EconomicRecord→Kernel X NextRecord) (n : ℕ) :
    ¬(response commonRecord ∘ₘ learnerState initial update commonRecord n=
        nextLaw he true A.reminderRegulator ∧
      response commonRecord ∘ₘ learnerState initial update commonRecord n=
        nextLaw he false A.controlRegulator) := by
  rintro ⟨hr,hc⟩
  exact A.laws_differ (hr.symm.trans hc)

theorem Arms.record_predictor (prediction : EconomicRecord→Measure NextRecord)
    [∀ h,IsProbabilityMeasure (prediction h)] :
    (∀ᵐ ω ∂μ,prediction (economicRecord A.reminderRegulator ω)=
      prediction (economicRecord A.controlRegulator ω)) ∧
    1/2-Q epsilon ≤ max
      (totalVariation (nextLaw he true A.reminderRegulator) (prediction commonRecord))
      (totalVariation (nextLaw he false A.controlRegulator) (prediction commonRecord)) := by
  constructor
  · filter_upwards [A.common_economics] with ω hh
    rw [hh.1,hh.2]
  · exact A.prediction_floor (prediction commonRecord)

theorem Arms.regret (a : Fin 2) :
    (1-Q epsilon)/4≤∫ y,deviationGain y.1 a ∂(nextLaw he true A.reminderRegulator) :=
  expected_reminder_gain he A.reminderRegulator a

theorem Arms.teaching : ∃ good : Set Ω,MeasurableSet good ∧
    0<μ.real good ∧ 1-Q epsilon≤μ.real good ∧ ∀ ω∈good,Taught he A.reminderRegulator ω := by
  obtain ⟨good,hg,hp,ht⟩ := taught_probability he A.reminderRegulator
  exact ⟨good,hg,by linarith [Q_small he],hp,ht⟩

end
end MindFormal.A630GameLearning.Source
