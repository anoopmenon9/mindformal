import MindFormal.Example.CompanionExchange.MeanSupportClosedData
import MindFormal.Example.CompanionExchange.MeanSupportFixed
import MindFormal.Tools.CompanionNativeSupport.SourceSplit

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.CompanionExchange.MeanSupport
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld PageReductions
open CountableScopeRepair DeterministicBrownianShift.Joint
open scoped NNReal
attribute [local instance] Classical.decEq

def subsystemIndex (i : Fin 2) : Coord :=
  if i = 0 then .inl (0, 0) else .inr (.inl 0)

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {B : Coord → ℝ≥0 → Ω → ℝ}

def originalSubsystem (hB : BrownianFiltration μ ℱ B) (ω : Ω) : SubsystemBank :=
  fun i ↦ ⟨fun t ↦ continuousSource hB (subsystemIndex i) t ω,
    continuousSource_continuous hB (subsystemIndex i) ω⟩

omit [IsProbabilityMeasure μ] in
theorem originalSubsystem_measurable (hB : BrownianFiltration μ ℱ B) :
    Measurable (originalSubsystem hB) :=
  Measurable.of_eval fun i ↦ ContinuousMap.measurable_iff_eval.mpr
    (continuousSource_measurable hB (subsystemIndex i))

variable [ℱ.IsRightContinuous] {singular : Bool} {hB : BrownianFiltration μ ℱ B}
  {r : PrimitiveGroup.NativeContinuation (group singular) hB}

/-- The projected native innovation is exactly the original independent
relation/activity source bank. All full native value rows remain present. -/
theorem projected_innovations (L : r.Regulator) (H : ℝ≥0) : ∀ᵐ ω ∂μ,
    ∀ w : C(HorizonTime H, State),
      (∀ t c, w t c = CompleteProjection.coordinateInnovation (complete L) () c
        ⟨t, t.property.1⟩ ω) →
      erasePath w = subsystemDriver H (originalSubsystem hB ω) := by
  have hr := ae_all_iff.mpr fun c : Coord ↦
    A640SharedReports.coordinate_constant_innovation (complete L) () H c
      (NativeBit.matrix (parameters singular) c) (fun _ _ _ ↦ rfl)
  have hb : ∀ᵐ ω ∂μ, ∀ j t, continuousSource hB j t ω = B j t ω :=
    ae_all_iff.mpr fun j ↦ (hB.brownian j).mk_ae_forall_eq
  filter_upwards [hr, hb] with ω hr hb w hw
  ext t c
  rcases c with ij | (i | (iba | il))
  · have hij : ij = (0, 0) := Subsingleton.elim _ _
    subst ij
    change w t (.inl (0, 0)) = _
    rw [hw, hr _ _ t.property.2]
    simp [subsystemDriver, originalSubsystem, subsystemIndex, NativeBit.matrix,
      parameters, source, hb]
  · have hi : i = 0 := Subsingleton.elim _ _
    subst i
    change w t (.inr (.inl 0)) = _
    rw [hw, hr _ _ t.property.2]
    simp [subsystemDriver, originalSubsystem, subsystemIndex, NativeBit.matrix,
      parameters, source, hb]
  · rfl
  · change w t (.inr (.inr (.inr il))) = _
    rw [hw, hr _ _ t.property.2]
    simp [subsystemDriver, NativeBit.matrix]

end
end MindFormal.CompanionExchange.MeanSupport
