import MindFormal.Tools.CountableScopeRepair.Projection
import MindFormal.Run.GroupsWorld.Admission
import MindFormal.Run.Ground
import MindFormal.Run.PhysicalGlobalAdaptation
import MindFormal.Run.PhysicalGlobalEquations
set_option linter.style.header false

namespace MindFormal.CountableScopeRepair
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
open ItoFiltration GroupsWorld

/-- An ordinary-floor comparison corner with zero entering release/pulse
clocks and a `PhysicalGlobalData` realization. This is narrower than a given
`GroupsWorld.CompleteExperiment`: additional II/III/activity ranges and merely
actual-history causal bounds are not represented here. These untagged ports
are retained as corner work; full-scope tags use `CompleteProjection` instead. -/
structure NativeHistory (Ω : Type*) [mΩ : MeasurableSpace Ω]
    (N n : ℕ) (T Λ J : Type*) [Fintype T] [Fintype Λ] [Countable J] where
  mind : EquationInstance N n T Λ J
  admission : HSInstanceAdmission mind
  ground : EquationGround Ω J
  completed : CompletedEquationGround ground
  horizon : ℝ≥0
  supportHistory : Ω → PhysicalGlobalData N n T Λ
  data_native : ∀ ω, (supportHistory ω).data = mind.drift
  reads_native : ∀ ω, (supportHistory ω).reads = mind.reads
  pause_native : ∀ ω, (supportHistory ω).pause = mind.pause
  state_adapted : ∀ t, Measurable[ground.filtration t]
    (fun ω ↦ (supportHistory ω).path t)
  records_adapted : ∀ H, Measurable[ground.filtration H]
    (fun ω ↦ ((supportHistory ω).toFinite H).coupledHistory)
  localTime : ℝ≥0 → ℕ → Ω → ℝ≥0
  localTime_le : ∀ H k ω, localTime H k ω ≤ H
  localTime_stopping : ∀ H k, IsStoppingTime ground.filtration
    (fun ω ↦ (localTime H k ω : WithTop ℝ≥0))
  localTime_exhausts : ∀ H, ∀ᵐ ω ∂ground.μ, ∃ K, ∀ k ≥ K, localTime H k ω = H
  localRow : ∀ H, ℕ → CoordinateIndex (Fin N) n T Λ →
    OriginalRow ground.filtration ground.μ H J
  localRow_native : ∀ H k, ∀ᵐ z ∂predMeasure ground.filtration ground.μ H,
    ∀ c j, localRow H k c j z = if z.1 ≤ localTime H k z.2 then
      mind.amplitude ((supportHistory z.2).state z.1,
        (supportHistory z.2).input z.1, (supportHistory z.2).pulse z.1) c j else 0
  driver_native : ∀ H k,
    letI := ground.probability
    let hB : BrownianFiltration ground.μ ground.filtration ground.brownian :=
      ⟨ground.isBrownian, ground.adapted, ground.joint_independent, ground.future_independent⟩
    ∀ᵐ ω ∂ground.μ, ∀ t ≤ H, ∀ c,
      (supportHistory ω).driver (min t (localTime H k ω)) c =
        rowCont hB H (localRow H k c) t ω

namespace NativeHistory
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Countable J]

theorem brownian (E : NativeHistory Ω N n T Λ J) :
    BrownianFiltration E.ground.μ E.ground.filtration E.ground.brownian :=
  ⟨E.ground.isBrownian, E.ground.adapted, E.ground.joint_independent, E.ground.future_independent⟩

def ownLoading (E : NativeHistory Ω N n T Λ J) (ω : Ω) (s : ℝ) :
    CoordinateIndex (Fin N) n T Λ → J → ℝ :=
  E.mind.amplitude ((E.supportHistory ω).state s,
    (E.supportHistory ω).input s, (E.supportHistory ω).pulse s)

def supportRecord (E : NativeHistory Ω N n T Λ J) (H : ℝ≥0) (c : Bool)
    (k : ℕ) (ω : Ω) : ActionSlot (Fin N) :=
  (((E.supportHistory ω).toFinite H).coupledHistory c).val.val k

theorem support_record_measurable (E : NativeHistory Ω N n T Λ J)
    (H : ℝ≥0) (c : Bool) (k : ℕ) : Measurable (E.supportRecord H c k) :=
  (((measurable_pi_apply k).comp (measurable_subtype_coe.comp
    (measurable_subtype_coe.comp ((measurable_pi_apply c).comp
      (E.records_adapted H)))))).mono (E.ground.filtration.le H) le_rfl

end NativeHistory
end
end MindFormal.CountableScopeRepair
