import MindFormal.Example.A617Settling.ResolventMixture
import MindFormal.Tools.A617Settling.ExponentialInvariance
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 256

/-! ST12 constructs an invariant probability of the complete uncapped native process. -/
namespace MindFormal.A617Settling
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable
variable {A : Type} [Fintype A] [Nonempty A]
variable {Ω : Type*} [MeasurableSpace Ω]

def FullStateInvariant (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (complete : CompletedEquationGround G)
    (π : ProbabilityMeasure (A595Continuing.GroupState A)) : Prop :=
  ∀ H : ℝ≥0, transition ε hε G complete H ∘ₘ (π : Measure (A595Continuing.GroupState A)) = π

theorem exists_fullState_invariant (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (complete : CompletedEquationGround G) :
    ∃ π : ProbabilityMeasure (A595Continuing.GroupState A),
      FullStateInvariant ε hε G complete π := by
  let : MetricSpace (A595Continuing.GroupState A) :=
    TopologicalSpace.metrizableSpaceMetric (A595Continuing.GroupState A)
  let s : A595Continuing.GroupState A :=
    (fun _ ↦ emptyCurrentMind 1 2 Unit Unit, fun _ ↦ false)
  obtain ⟨π,hπ⟩ := exists_resolvent_invariant ε hε G complete s
  have hi : SemigroupMixtures.mixture (jointTransition ε hε G complete) exponentialTime ∘ₘ
      (π : Measure (A595Continuing.GroupState A)) = π := by
    rw [← resolvent_eq_mixture]
    exact hπ
  have hall := SemigroupMixtures.invariant_all_times (jointTransition ε hε G complete)
    (jointTransition_ck ε hε G complete) exponentialTime rfl
    (π : Measure (A595Continuing.GroupState A)) hi
  refine ⟨π,fun H ↦ ?_⟩
  have he : SemigroupMixtures.slice (jointTransition ε hε G complete) H =
      transition ε hε G complete H := by
    ext x : 1
    exact jointTransition_apply ε hε G complete H x
  have hh := hall H
  rw [he] at hh
  exact hh

end
end MindFormal.A617Settling
