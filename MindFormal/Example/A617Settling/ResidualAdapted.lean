import MindFormal.Example.A617Settling.ResidualPath
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 256

/-! Original-filtration adaptation of the full residual settling process.
Stopping the continuous source at the evaluation time does not change the
installed finite segment, and makes all its arguments past measurable. -/
namespace MindFormal.A617Settling
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

variable {A : Type} [Fintype A] [Nonempty A]
variable {Ω : Type*} [MeasurableSpace Ω]

def residualSources (G : EquationGround Ω (A × UnconfinedLearning.Coord))
    (ω : Ω) : A595Continuing.GroupSource A :=
  BrownianFiltration.continuousSources
    (Sum.elim G.brownian (fun e : Empty ↦ nomatch e)) ω

omit [Nonempty A] in
theorem residual_stopped_segment (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (complete : CompletedEquationGround G)
    (H : ℝ≥0) (s : A595Continuing.GroupState A) (w : A595Continuing.GroupSource A) :
    residualSegment ε hε G complete H s (fun j ↦ SourceReplay.stopped H (w j)) =
      residualSegment ε hε G complete H s w := by
  unfold residualSegment A595Continuing.groupProgram HomogeneousGroupWorld.program
    AdmittedGroup.currentSegment CurrentSegmentProgram.residual
  congr 1
  congr 1
  funext a
  congr 1
  ext t i
  change (∑ j, (A595Continuing.groupConstantNoise .settling ε a).matrix i j *
    (w (.inl j) (min ⟨t, t.property.1⟩ H) - w (.inl j) (min 0 H))) =
    ∑ j, (A595Continuing.groupConstantNoise .settling ε a).matrix i j *
      (w (.inl j) ⟨t, t.property.1⟩ - w (.inl j) 0)
  rw [min_eq_left (show (⟨t, t.property.1⟩ : ℝ≥0) ≤ H from t.property.2),
    min_eq_left (show (0 : ℝ≥0) ≤ H from bot_le)]

theorem residual_path_adapted (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (complete : CompletedEquationGround G)
    (s : A595Continuing.GroupState A) (a : A) (t : ℝ≥0) :
    Measurable[G.filtration t]
      (fun ω ↦ residualPath ε hε G complete s (residualSources G ω) a t) := by
  let hB := A595Continuing.sourceLaw_empty G
  have hsource j u := (hB.continuousSources_adapted complete j (min u t)).mono
    (G.filtration.mono (min_le_right _ _)) le_rfl
  have hw : Measurable[G.filtration t]
      (fun ω j ↦ SourceReplay.stopped t (residualSources G ω j)) := by
    let : MeasurableSpace Ω := G.filtration t
    apply Measurable.of_eval
    intro j
    apply ContinuousMap.measurable_iff_eval.mpr
    intro u
    exact hsource j u
  let P := A595Continuing.groupProgram .settling ε hε G complete t
  have hx : Measurable
      (fun p : A595Continuing.GroupState A × A595Continuing.GroupSource A ↦
        (P.residual p).path a ⟨t, t.coe_nonneg, le_rfl⟩) := by
    change Measurable (fun p ↦
      (P.residual p).response (P.residual p).history ⟨t, t.coe_nonneg, le_rfl⟩ a)
    have he := (ContinuousMap.measurable_eval
      (⟨t, t.coe_nonneg, le_rfl⟩ : HorizonTime (t : ℝ))).comp
        P.constructed_measurable.2
    exact (measurable_pi_apply a).comp he
  have he (ω : Ω) :
      residualPath ε hε G complete s (residualSources G ω) a t =
        (P.residual (s, fun j ↦ SourceReplay.stopped t (residualSources G ω j))).path a
          ⟨t, t.coe_nonneg, le_rfl⟩ := by
    rw [residual_path_eq ε hε G complete s (residualSources G ω) a t t le_rfl]
    exact congrArg (fun D ↦ D.path a ⟨t, t.coe_nonneg, le_rfl⟩)
      (residual_stopped_segment ε hε G complete t s (residualSources G ω)).symm
  let : MeasurableSpace Ω := G.filtration t
  have hh := hx.comp ((measurable_const (a := s)).prodMk hw)
  convert hh using 1
  funext ω
  exact he ω

omit [Nonempty A] [Fintype A] in
theorem residual_source_identification [Finite A]
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) :
    ∀ᵐ ω ∂G.μ, ∀ j t, residualSources G ω (.inl j) t = G.brownian j t ω := by
  let := Fintype.ofFinite A
  filter_upwards [(A595Continuing.sourceLaw_empty G).continuousSources_eq] with ω hω j t
  exact hω (.inl j) t

end
end MindFormal.A617Settling
