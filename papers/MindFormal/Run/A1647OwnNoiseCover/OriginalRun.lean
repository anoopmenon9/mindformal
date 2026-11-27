/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Run.A1553NativeStopping.CutExperiment
import MindFormal.Run.A759CompleteRestart.CutNative
import MindFormal.Run.A1647OwnNoiseCover.Dynamics
import MindFormal.Run.A1647OwnNoiseCover.G01Admission
import MindFormal.Run.A1647OwnNoiseCover.G01Normal
import MindFormal.Run.A1647OwnNoiseCover.G01Windows

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A1647OwnNoiseCover.G01

noncomputable section

open Set Filter MeasureTheory ProbabilityTheory GroupsWorld ItoFiltration A771GlobalWellPosed
open scoped NNReal

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] [Fintype J]
  {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]
  {G : EquationGround Ω J} {I : EquationInstance N n T Λ J}
  (S : EquationStart G N n T Λ) (A : InstanceAdmission I)
  (hG : CompletedEquationGround G) (U : ConstructedWorld I G)
  [G.filtration.IsRightContinuous]

local instance : IsProbabilityMeasure G.μ := G.probability

/-- The original finite G01 construction, including its start, both records
and all original stochastic rows, is a complete run on its own ground. -/
def complete : Run (basis G) N n T Λ where
  observed := observed S A hG U
  admitted _ := finiteAdmission A
  equations := equations S A hG U
  normal := normal S A hG U
  receipts := receipts S A hG U

theorem complete_floor : FloorOnly (complete S A hG U) :=
  ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ _ _ _ ↦ rfl⟩

theorem complete_clocks : CarriedClocks (complete S A hG U) := by
  constructor
  · exact .of_forall fun _ c ↦ (A.pause_positive c).le
  · exact .of_forall fun _ ↦ Or.inl ⟨rfl, rfl⟩

/-- The consumer's explicit path and records are the literal G01 ones. -/
theorem complete_identifies :
    (∀ a t ω, (complete S A hG U).observed.path a t ω = globalRun S A hG U t ω) ∧
    (∀ᵐ ω ∂G.μ, (complete S A hG U).observed.path () 0 ω = (S.state ω).val) ∧
    ∀ H ω a, (complete S A hG U).observed.records H ω a =
      procRecords I.reads I.pause A.pause_positive (globalRun_continuous S A hG U) H ω :=
  ⟨fun _ _ _ ↦ rfl, path_initial S A hG U, records_eq S A hG U⟩

end
end MindFormal.A1647OwnNoiseCover.G01

namespace MindFormal.A1647OwnNoiseCover

noncomputable section

open Set MeasureTheory ProbabilityTheory
open scoped NNReal

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω]
  {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : Run hB N n T Λ)

/-- The elapsed equations at the original stopping cut have the usual
conditions and recover the original calendar for both clock histories. -/
structure NativeCut [Countable J] {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime ℱ (fun ω ↦ (τ ω : WithTop ℝ≥0))) : Prop where
  rightContinuous : (A699Shared.cutFiltration hτ).IsRightContinuous
  completed : ∀ A : Set Ω, μ A = 0 → MeasurableSet[A699Shared.cutFiltration hτ 0] A
  equations : A759CompleteRestart.CutNative hB E.observed.member hτ
    (A699Shared.cutObserved E.observed hτ) (A699Shared.cutEmit E.observed E.receipts τ)
  records : ∀ (H : ℝ≥0) (ω : Ω) (c : Bool),
    joinHistory (τ ω) (actionPast (τ ω) (E.observed.records (τ ω) ω () c).val)
      ((A699Shared.cutObserved E.observed hτ).records H ω () c).val =
        (E.observed.records (τ ω + H) ω () c).val

theorem native_cut [Countable J] [ℱ.IsRightContinuous]
    (hnull : ∀ A : Set Ω, μ A = 0 → MeasurableSet[ℱ 0] A)
    (floor : A674GeneralNoise.FloorOnly E) {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime ℱ (fun ω ↦ (τ ω : WithTop ℝ≥0))) : NativeCut E hτ := by
  refine ⟨A1553NativeStopping.cut_rightContinuous hτ, A1553NativeStopping.cut_null hτ hnull,
    A759CompleteRestart.actual_cutNative hB E floor hτ,
    fun H ω c ↦ A699Shared.cut_record_update E.observed hτ H ω () c⟩

end
end MindFormal.A1647OwnNoiseCover
