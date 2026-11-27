import MindFormal.Example.A617Settling.ResidualNative
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! Joint measurable observations of the installed full-state segments. -/
namespace MindFormal.A617Settling.Residual
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable
variable {A : Type} [Fintype A] [Nonempty A]
variable {Ω : Type*} [MeasurableSpace Ω]

theorem native_path_joint (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (complete : CompletedEquationGround G)
    (s : A595Continuing.GroupState A) (a : A) :
    Measurable (fun p : ℝ × Ω ↦ (native ε hε G complete s a p.2).realPath p.1) := by
  apply measurable_uncurry_of_continuous_of_measurable
    (u := fun t ω ↦ (native ε hε G complete s a ω).realPath t)
  · intro ω
    exact (native ε hε G complete s a ω).realPath.continuous
  · intro t
    have hm := (native_path_adapted ε hε G complete s a t.toNNReal).mono
      (G.filtration.le _) le_rfl
    exact hm

def finiteInput (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (complete : CompletedEquationGround G)
    (s : A595Continuing.GroupState A) (a : A) (H : ℝ≥0) (t : ℝ) (ω : Ω) : Fin 1 → ℝ :=
  let D := residualSegment ε hε G complete H s (residualSources G ω)
  D.input D.history a t

theorem finiteInput_joint (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (complete : CompletedEquationGround G)
    (s : A595Continuing.GroupState A) (a : A) (H : ℝ≥0) :
    Measurable (fun p : ℝ × Ω ↦ finiteInput ε hε G complete s a H p.1 p.2) := by
  let P := A595Continuing.groupProgram .settling ε hε G complete H
  have hsource : Measurable (residualSources G) :=
    (A595Continuing.sourceLaw_empty G).continuousSources_measurable complete
  have hr : Measurable (fun ω ↦
      (residualSegment ε hε G complete H s (residualSources G ω)).history) :=
    P.constructed_measurable.1.comp ((measurable_const (a := s)).prodMk hsource)
  have hp : Measurable (fun p : ℝ × Ω ↦ (s.2, fun b ↦ actionPast (max p.1 0)
      ((residualSegment ε hε G complete H s (residualSources G p.2)).history
        (b,false)).val)) := by
    apply (measurable_const (a := s.2)).prodMk
    apply Measurable.of_eval
    intro b
    exact actionPast_measurable.comp ((measurable_fst.max measurable_const).prodMk
      ((measurable_subtype_coe.comp ((measurable_pi_apply (b,false)).comp hr)).comp
        measurable_snd))
  have hb := A595Continuing.advanceBits_measurable.comp hp
  have hv := (A595Continuing.received_measurable a).comp hb
  apply Measurable.of_eval
  intro i
  convert hv using 1
  funext p
  unfold finiteInput
  rw [ResidualGroupData.input, physical_group_input]
  rfl

theorem finiteInput_eq (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (complete : CompletedEquationGround G)
    (s : A595Continuing.GroupState A) (a : A) (H : ℝ≥0)
    (t : ℝ) (ht : t ∈ Ico 0 (H : ℝ)) (ω : Ω) :
    (native ε hε G complete s a ω).input t =
      finiteInput ε hε G complete s a H t ω :=
  (residual_fields_before ε hε G complete s (residualSources G ω) a H).1 ht

end
end MindFormal.A617Settling.Residual
