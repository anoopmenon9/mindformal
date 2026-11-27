import MindFormal.Run.PhysicalGroupMember
import MindFormal.Run.ChapterBundles
import MindFormal.Run.GroupWorldProgram
set_option linter.style.header false

namespace MindFormal
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal

/-- Admission-and-adapter data for the declared state-independent case.
No paths or identification certificates are fields. The finite/global group
and every single-mind experiment below are computed from these primitive data. -/
structure AdmittedGroup (Ω A : Type*) [MeasurableSpace Ω]
    (N n : A → ℕ) (T Λ : A → Type*) [∀ a, Fintype (T a)] [∀ a, Fintype (Λ a)]
    (J : Type*) [Fintype J] where
  mind : (a : A) → EquationInstance (N a) (n a) (T a) (Λ a) J
  admission : ∀ a, InstanceAdmission (mind a)
  constant : ∀ a, ConstantInstanceNoise (mind a)
  ground : EquationGround Ω J
  completed : CompletedEquationGround ground
  world : GroupEquationWorld mind ground
  start : (a : A) → EquationStart ground (N a) (n a) (T a) (Λ a)

variable {Ω A : Type*} [MeasurableSpace Ω]
  {N n : A → ℕ} {T Λ : A → Type*} [∀ a, Fintype (T a)] [∀ a, Fintype (Λ a)]
  {J : Type*} [Fintype J]

/-- Compute every solver input from the original admitted minds, declared
world and ground's Brownian sources. Member loading rows need not coincide. -/
def AdmittedGroup.data (E : AdmittedGroup Ω A N n T Λ J) :
    PhysicalGroupNoiseData Ω A N n T Λ J
      (fun a ↦ constantCase Ω (CoordinateIndex (Fin (N a)) (n a) (T a) (Λ a)) J) where
  μ := E.ground.μ
  filtration := E.ground.filtration
  complete := E.completed
  data := fun a ↦ canonicalPresenceData (E.mind a).drift
  regular := fun a ↦ canonicalPresence_regular_of_primitives (E.mind a).drift
    (E.admission a).regular (E.admission a).presence_derivative_lipschitz
  rate_nonneg := fun a l ↦ ((E.admission a).rate_positive l).le
  start := fun z a ↦ (E.start a).state z
  start_measurable := fun a ↦ (E.start a).measurable
  noise := fun a ↦ (E.constant a).noise E.ground
  trace_zero := fun a ↦ (E.constant a).trace_zero (E.admission a) E.ground
  world := E.world.world
  joint := E.world.joint E.completed
  progressive := E.world.progressive E.completed
  common_bound := E.world.common_bound
  nonnegative := E.world.nonnegative
  pause := fun a ↦ (E.mind a).pause
  pause_pos := fun a ↦ (E.admission a).pause_positive
  reads := fun a ↦ (E.mind a).reads

variable [Fintype A] [Nonempty A]

/-- The single-mind constructor's world is computed from the actual group
input. Its causal and physical hypotheses are proved, including sensed support. -/
def AdmittedGroup.memberWorld (E : AdmittedGroup Ω A N n T Λ J) (a : A) :
    ConstructedWorld (E.mind a) E.ground where
  world := E.data.memberWorld a
  causal := physicalGroup_memberWorld_causal E.data a
  nonnegative := (E.data.memberData a).nonnegative
  off_sensed := by
    classical
    intro z h hh t ht i hi
    change (E.data.globalData z).input t.toNNReal a i = 0
    let k : FiniteClocks.Histories A N := fun b ↦
      ((E.data.globalData z).toFinite t.toNNReal).history (b, false)
    change (if E.data.Good z then
      E.world.world t.toNNReal (fun b ↦ actionPast t.toNNReal (k b).val) z a else 0) i = 0
    split_ifs with hz
    · exact E.world.off_sensed z k a t.toNNReal t.toNNReal.property i hi
    · rfl

/-- The original constant-noise single-mind experiment for an actual member.
Its source, amplitude, start and all mind coefficients are the original ones. -/
def AdmittedGroup.member (E : AdmittedGroup Ω A N n T Λ J) (a : A) :
    AdmittedExperiment Ω (N a) (n a) (T a) (Λ a) J where
  mind := E.mind a
  admission := E.admission a
  constant := E.constant a
  ground := E.ground
  completed := E.completed
  world := E.memberWorld a
  start := E.start a

/-- Every admitted group member is its original single-mind run, driven by
its own amplitude matrix times the common ground's sources. Equality holds
simultaneously for every finite horizon, all coordinates and both timed records. -/
theorem admittedGroup_member_identification (E : AdmittedGroup Ω A N n T Λ J) :
    ∀ᵐ z ∂E.ground.μ, ∀ a H,
      (fun c ↦ ((E.data.globalData z).toFinite H).history (a, c)) =
        (((E.member a).data.toPhysicalBrownianData.globalData z).toFinite H).coupledHistory ∧
      ((E.data.globalData z).toFinite H).path a =
        (((E.member a).data.toPhysicalBrownianData.globalData z).toFinite H).coupledPath :=
  physicalGroup_member_identification E.data

/-- Direct global path identification for applying existing single-mind
theorems to actual group paths. No comparison path or coupling premise enters. -/
theorem admittedGroup_member_path (E : AdmittedGroup Ω A N n T Λ J) :
    ∀ᵐ z ∂E.ground.μ, ∀ a t,
      (E.data.globalData z).path a t =
        ((E.member a).data.toPhysicalBrownianData.globalData z).path t :=
  physicalGroup_member_path E.data

/-- Inhabitation from any finite nonempty family of admitted primitive
minds, with independently chosen dimensions, and any declared joint world.
The result supplies the unique finite group solutions at every horizon and
their simultaneous identification with the original single-mind experiments;
no coupled solution, event history or member-identification field is given. -/
theorem admittedGroup_exists_unique
    (I : (a : A) → EquationInstance (N a) (n a) (T a) (Λ a) J)
    (admission : ∀ a, InstanceAdmission (I a))
    (constant : ∀ a, ConstantInstanceNoise (I a))
    (ground : EquationGround Ω J) (completed : CompletedEquationGround ground)
    (world : GroupEquationWorld I ground)
    (start : (a : A) → EquationStart ground (N a) (n a) (T a) (Λ a)) :
    let E : AdmittedGroup Ω A N n T Λ J :=
      ⟨I, admission, constant, ground, completed, world, start⟩
    (∀ ω (H : ℝ≥0), ∃! p :
      ((a : A) → C(HorizonTime (H : ℝ), PhysicalState (N a) (n a) (T a) (Λ a))) ×
        FiniteClocks.Histories (A × Bool) (fun c ↦ N c.1),
      PhysicalGroupSolution ((E.data.globalData ω).toFinite H) p.1 p.2) ∧
    ∀ᵐ ω ∂ground.μ, ∀ a t,
      (E.data.globalData ω).path a t =
        ((E.member a).data.toPhysicalBrownianData.globalData ω).path t := by
  dsimp only
  let E : AdmittedGroup Ω A N n T Λ J :=
    ⟨I, admission, constant, ground, completed, world, start⟩
  refine ⟨?_, admittedGroup_member_path E⟩
  intro ω H
  let D := (E.data.globalData ω).toFinite H
  exact physical_group_exists_unique H.property D.member D.world

end
end MindFormal
