import MindFormal.Example.A595Continuing.Template
import MindFormal.Run.ResidualHorizon
import MindFormal.Tools.HorizonGluing
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 256

/-! Closed-horizon compatibility of the installed settling segments from
every full sufficient state, including unfinished pulses and both releases.
Only the existing residual solution is used. -/
namespace MindFormal.A617Settling
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

variable {A : Type} [Fintype A] [Nonempty A]
variable {Ω : Type*} [MeasurableSpace Ω]

def residualSegment (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (complete : CompletedEquationGround G)
    (H : ℝ≥0) (s : A595Continuing.GroupState A) (w : A595Continuing.GroupSource A) :=
  (A595Continuing.groupProgram .settling ε hε G complete H).residual (s,w)

omit [Nonempty A] in
theorem residual_prefix (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (complete : CompletedEquationGround G)
    (H K : ℝ≥0) (h : H ≤ K) (s : A595Continuing.GroupState A)
    (w : A595Continuing.GroupSource A) :
    (residualSegment ε hε G complete K s w).prefix ⟨H, H.coe_nonneg, h⟩ =
      residualSegment ε hε G complete H s w := rfl

theorem residual_path_compatible (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (complete : CompletedEquationGround G)
    (H K : ℝ≥0) (h : H ≤ K) (s : A595Continuing.GroupState A)
    (w : A595Continuing.GroupSource A) (a : A) :
    prefixPath ⟨H, H.coe_nonneg, h⟩ ((residualSegment ε hε G complete K s w).path a) =
      (residualSegment ε hε G complete H s w).path a := by
  have hh := (residual_group_horizon (residualSegment ε hε G complete K s w)
    ⟨H, H.coe_nonneg, h⟩).1
  rw [residual_prefix ε hε G complete H K h s w] at hh
  exact congrFun hh a

def residualPath (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (complete : CompletedEquationGround G)
    (s : A595Continuing.GroupState A) (w : A595Continuing.GroupSource A) (a : A) :
    C(ℝ≥0, PhysicalState 1 2 Unit Unit) :=
  horizonGluedPath (fun H ↦ (residualSegment ε hε G complete H s w).path a)
    (fun H K h ↦ residual_path_compatible ε hε G complete H K h s w a)

theorem residual_path_eq (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (complete : CompletedEquationGround G)
    (s : A595Continuing.GroupState A) (w : A595Continuing.GroupSource A) (a : A)
    (H t : ℝ≥0) (ht : t ≤ H) :
    residualPath ε hε G complete s w a t =
      (residualSegment ε hε G complete H s w).path a ⟨t, t.coe_nonneg, ht⟩ := by
  exact horizonGluedValue_eq
    (fun K ↦ (residualSegment ε hε G complete K s w).path a)
    (fun H K h ↦ residual_path_compatible ε hε G complete H K h s w a) H t ht

theorem residual_path_zero (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (complete : CompletedEquationGround G)
    (s : A595Continuing.GroupState A) (w : A595Continuing.GroupSource A) (a : A) :
    residualPath ε hε G complete s w a 0 = (s.1 a).1 := by
  rw [residual_path_eq ε hε G complete s w a 0 0 le_rfl]
  apply Subtype.ext
  exact (residual_group_response_spec (residualSegment ε hε G complete 0 s w) _ a).1

end
end MindFormal.A617Settling
